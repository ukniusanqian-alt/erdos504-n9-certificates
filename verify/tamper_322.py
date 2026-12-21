#!/usr/bin/env python3
"""Negative tests for run_322.py: damaged inputs must be rejected, and for the stated reason.

    python3 verify/tamper_322.py [--data data322] [--proofs proofs] [--build build] [--jobs N]

Every test is a complete run of run_322.py on a damaged copy of the data (the last two on a damaged proof or
formula together with the real proof).  A test counts only if the run ends with exit code 1 and the expected
message.  The undamaged data are run first and must pass.  Needs about 2 GB of free disk for the proof tests.
"""
import argparse, ctypes, lzma, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_322 as R


def main():
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data322'))
    ap.add_argument('--proofs', default=os.path.join(root, 'proofs'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    args = ap.parse_args()
    os.makedirs(args.build, exist_ok=True)
    results = []

    def run(data, proofs=None):
        cmd = [sys.executable, os.path.join(HERE, 'run_322.py'), '--data', data, '--build', args.build, '--jobs', str(args.jobs)]
        cmd += ['--proofs', proofs] if proofs else ['--no-proofs']
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        lines = p.stdout.decode(errors='replace').strip().splitlines()
        return p.returncode, lines[-1] if lines else ''

    code, last = run(args.data)
    if code != 2 or not last.startswith('INCOMPLETE: the certificates and the formula passed'):
        print('the undamaged data do not pass:', last)
        return 1
    print('undamaged data: passed (certificates and formula)', flush=True)

    # the tables of run_322, to choose damages that really are damages
    R.ARGS = args
    R.setup()
    lib = R.load_kernel()
    pm3, pm5 = R.G['pm3'], R.G['pm5']
    seeds = [[int(t) for t in ln.split()] for ln in open(os.path.join(args.data, 'seeds.txt'))]
    T, removed, rows, _ = R.parse_group('group1.txt')
    parts = [ln.split() for ln in open(os.path.join(args.data, 'partitions.txt'))]
    cnf = open(os.path.join(args.data, 'formula.cnf')).read().split('\n')[:-1]
    nv, nc = int(cnf[0].split()[2]), int(cnf[0].split()[3])

    def attempt(name, expect, damage, proofs=None, real_proof=False):
        with tempfile.TemporaryDirectory(dir=args.build) as tmp:
            data = os.path.join(tmp, 'data')
            shutil.copytree(args.data, data)
            pdir = None
            if proofs is not None:
                pdir = os.path.join(tmp, 'proofs')
                os.makedirs(pdir)
                proofs(os.path.join(pdir, R.PROOF))
            elif real_proof:
                pdir = args.proofs
            damage(data)
            code, last = run(data, pdir)
        fine = code == 1 and last.startswith('NOT VERIFIED') and expect in last
        results.append((name, fine))
        print(('rejected: ' if fine else 'NOT REJECTED AS EXPECTED: ') + name + '\n      ' + last[:170], flush=True)

    def write(name, lines):
        def f(data):
            with open(os.path.join(data, name), 'w') as out:
                out.write('\n'.join(lines) + '\n')
        return f

    def group_file(T_, removed_, rows_):
        return ['three ' + ' '.join(map(str, T_)), 'removed ' + ' '.join(map(str, removed_))] + ['row ' + ' '.join(map(str, [w] + r)) for w, r in rows_]

    def formula(clauses):
        return write('formula.cnf', [f'p cnf {nv} {len(clauses)}'] + clauses)

    # 1. a seed with one word dropped that survives the filtering
    k, S = next((k, s[:i] + s[i + 1:]) for k, s in enumerate(seeds) for i in range(len(s))
                if not R.impossible(lib, [pm3[x] for x in s[:i] + s[i + 1:]]))
    damaged = [' '.join(map(str, S if j == k else s)) for j, s in enumerate(seeds)]
    attempt('seed: one word dropped', 'a seed image survives', write('seeds.txt', damaged))

    # 2. a five-flip word declared removed that can stand next to the group
    D = (ctypes.c_uint64 * (R.NMAX * R.NMAX))()
    fam = [pm3[i] for i in T]
    assert not R.impossible(lib, fam, D)
    out = (ctypes.c_ubyte * 1)()
    gone = set(removed)

    def survives(v):
        lib.a_extend(R.masks([a for a, _ in fam]), R.masks([b for _, b in fam]), len(fam), D, R.masks([pm5[v][0]]), R.masks([pm5[v][1]]), 1, out)
        return out[0] == 1
    v = next(v for v in range(R.N5) if v not in gone and survives(v))
    rows_wo = [(w, [u for u in r if u != v]) for w, r in rows]
    attempt('group: a five-flip word removed without reason', 'a removed five-flip word survives',
            write('group1.txt', group_file(T, sorted(removed + [v]), [x for x in rows_wo if x[1]])))

    # 3. two rows merged into one that contains two compatible words
    i, j = next((i, j) for i in range(len(rows)) for j in range(i + 1, len(rows))
                if any(pm5[a][0] & pm5[b][1] for a in rows[i][1] for b in rows[j][1] if a != b))
    merged = (rows[i][0], sorted(set(rows[i][1]) | set(rows[j][1])))
    attempt('group: two rows merged', 'a row contains two compatible words',
            write('group1.txt', group_file(T, removed, [merged] + [r for n, r in enumerate(rows) if n not in (i, j)])))

    # 4. the fifty heaviest rows deleted (the top-ups make the cost too large)
    light = sorted(rows, key=lambda r: -r[0])[50:]
    attempt('group: fifty heaviest rows deleted', 'cost too large', write('group1.txt', group_file(T, removed, light)))

    # 5. a word of the group dropped (then some removed word is no longer excluded, or the group is another set)
    attempt('group: the first forty words of the group dropped', 'a removed five-flip word survives', write('group1.txt', group_file(T[40:], removed, rows)))

    # 6. a word moved to a class of the same partition that contains a word compatible with it
    x = int(parts[0][-1])
    c = next(n for n, p in enumerate(parts) if n and p[0] == '0' and any(pm3[x][0] & pm3[int(y)][1] for y in p[1:]))
    moved = [list(p) for p in parts]
    moved[0] = moved[0][:-1]
    moved[c] = [moved[c][0]] + [str(y) for y in sorted([x] + [int(y) for y in moved[c][1:]])]
    attempt('partition: a word moved to another class', 'two compatible words in one class', write('partitions.txt', [' '.join(p) for p in moved]))

    # 7. - 12. formula
    extra = ' '.join(str(-x - 1) for x in S) + ' 0'
    attempt('formula: an extra clause forbidding a set that was not verified', 'none of the verified sets', formula(cnf[1:] + [extra]))
    attempt('formula: an extra unit clause on a class variable', 'formula.cnf: unjustified clause', formula(cnf[1:] + [f'{R.class_vars(1, 5)} 0']))
    n_index = next(n for n, c in enumerate(cnf) if n and all(int(x) > R.N3 for x in c.split()[:-1]))
    named = cnf[n_index].split()[:-1]
    attempt('formula: a second clause of kind N', 'more than one clause of kind N', formula(cnf[1:] + [f'{R.class_vars(0, 2)} {R.class_vars(0, 5)} 0']))
    fewer = cnf[1:n_index] + [' '.join(named[1:]) + ' 0'] + cnf[n_index + 1:]
    attempt('formula: N names one class fewer', 'cannot be rotated onto a named class', formula(fewer))
    attempt('formula: a clause dropped, header unchanged', 'formula.cnf: header', write('formula.cnf', cnf[:-1]))
    attempt('formula: N removed', 'clause N is missing', formula(cnf[1:n_index] + cnf[n_index + 1:]))

    # 13. the first 60 % of the proof
    real = os.path.join(args.proofs, R.PROOF)
    if not os.path.exists(real):
        print('proof file not found: the two proof tests are skipped')
    else:
        def truncated(path):
            size = 0
            with lzma.open(real, 'rb') as src:
                while src.read(1 << 22):
                    size = src.tell()
            with lzma.open(real, 'rb') as src, lzma.open(path, 'wb', preset=0) as dst:
                left = size * 6 // 10
                while left > 0:
                    block = src.read(min(1 << 22, left))
                    dst.write(block[:block.rfind(b'\n') + 1] if left <= len(block) else block)
                    left -= len(block)
        attempt('proof: only the first 60 %', 'the proof was rejected', lambda data: None, proofs=truncated)
        # 14. the real proof against the formula with one clause removed (the clause numbers no longer fit)
        attempt('proof: checked against the formula with its first clause removed', 'the proof was rejected', formula(cnf[2:]), real_proof=True)

    bad = [n for n, ok in results if not ok]
    print()
    print(f'ALL {len(results)} TAMPERED INPUTS WERE REJECTED.' if not bad else f'NOT REJECTED AS EXPECTED: {bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
