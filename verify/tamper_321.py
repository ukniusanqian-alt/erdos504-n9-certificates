#!/usr/bin/env python3
"""Negative tests for run_321.py: damaged inputs must be rejected, and for the stated reason.

    python3 verify/tamper_321.py [--data data321] [--proofs proofs] [--build build] [--jobs N]

Every test is a complete run of run_321.py on a damaged copy of the data (the last three on damaged or
exchanged proofs, or on a damaged formula together with the real proofs).  A test counts only if the run ends
with exit code 1 and the expected message.  The undamaged data are run first and must pass.
Needs about 2 GB of free disk for the proof tests; about a quarter of an hour on 12 cores.
"""
import argparse, ctypes, lzma, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_321 as R


def main():
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data321'))
    ap.add_argument('--proofs', default=os.path.join(root, 'proofs'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    args = ap.parse_args()
    os.makedirs(args.build, exist_ok=True)
    results = []

    def run(data, proofs=None):
        cmd = [sys.executable, os.path.join(HERE, 'run_321.py'), '--data', data, '--build', args.build, '--jobs', str(args.jobs)]
        cmd += ['--proofs', proofs] if proofs else ['--no-proofs']
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        lines = p.stdout.decode(errors='replace').strip().splitlines()
        return p.returncode, lines[-1] if lines else ''

    code, last = run(args.data)
    if code != 2 or not last.startswith('INCOMPLETE: the certificates and the formulas passed'):
        print('the undamaged data do not pass:', last)
        return 1
    print('undamaged data: passed (certificates and formulas)', flush=True)

    # the tables of run_321, to choose damages that really are damages
    R.ARGS = args
    R.setup()
    lib = R.G['lib'] = R.load_kernel()
    R.read_phase()
    pm1, pm3, pm5, phase = R.G['pm1'], R.G['pm3'], R.G['pm5'], R.G['phase']

    def lines_of(name):
        return open(os.path.join(args.data, name)).read().split('\n')[:-1]
    seeds_a = [[int(t) for t in ln.split()] for ln in lines_of('a/seeds.txt')]
    seeds_b = [[int(t) for t in ln.split()] for ln in lines_of('b/seeds.txt')]
    gname = sorted(n for n in os.listdir(os.path.join(args.data, 'a')) if n.startswith('group'))[0]
    T, removed, rows, _ = R.parse_group('a/' + gname)
    parts = [ln.split() for ln in lines_of('partitions.txt')]
    cnf = {x: lines_of(x + '/formula.cnf') for x in 'ab'}
    real = {x: os.path.join(args.proofs, getattr(R, 'PROOF_' + x.upper())) for x in 'ab'}

    def attempt(name, expect, damage, proofs=None):
        """proofs: None = run with --no-proofs; otherwise a dict part -> function(path) writing a replacement proof."""
        with tempfile.TemporaryDirectory(dir=args.build) as tmp:
            data = os.path.join(tmp, 'data')
            shutil.copytree(args.data, data)
            pdir = None
            if proofs is not None:
                pdir = os.path.join(tmp, 'proofs')
                os.makedirs(pdir)
                for x in 'ab':
                    target = os.path.join(pdir, os.path.basename(real[x]))
                    if x in proofs:
                        proofs[x](target)
                    else:
                        os.symlink(os.path.abspath(real[x]), target)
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

    def formula(x, clauses):
        return write(x + '/formula.cnf', [f'p cnf {R.NV} {len(clauses)}'] + clauses)

    def fam_b(s):
        return [pm3[i] for i in s if i < R.N3] + [pm1[phase[i - R.N3]] for i in s if i >= R.N3]

    # ---- part A: certificates ----
    k, S = next((k, s[:i] + s[i + 1:]) for k, s in enumerate(seeds_a) for i in range(len(s))
                if not R.impossible(lib, [pm3[x] for x in s[:i] + s[i + 1:]]))
    attempt('A, seed: one word dropped', 'a seed image survives',
            write('a/seeds.txt', [' '.join(map(str, S if j == k else s)) for j, s in enumerate(seeds_a)]))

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
    attempt('A, group: a five-flip word removed without reason', 'a removed five-flip word survives',
            write('a/' + gname, group_file(T, sorted(removed + [v]), [x for x in rows_wo if x[1]])))
    i, j = next((i, j) for i in range(len(rows)) for j in range(i + 1, len(rows))
                if any(pm5[a][0] & pm5[b][1] for a in rows[i][1] for b in rows[j][1] if a != b))
    merged = (rows[i][0], sorted(set(rows[i][1]) | set(rows[j][1])))
    attempt('A, group: two rows merged', 'a row contains two compatible words',
            write('a/' + gname, group_file(T, removed, [merged] + [r for n, r in enumerate(rows) if n not in (i, j)])))
    attempt('A, group: fifty heaviest rows deleted', 'cost too large',
            write('a/' + gname, group_file(T, removed, sorted(rows, key=lambda r: -r[0])[50:])))

    # ---- partitions ----
    x = int(parts[0][-1])
    c = next(n for n, p in enumerate(parts) if n and p[0] == '0' and any(pm3[x][0] & pm3[int(y)][1] for y in p[1:]))
    moved = [list(p) for p in parts]
    moved[0] = moved[0][:-1]
    moved[c] = [moved[c][0]] + [str(y) for y in sorted([x] + [int(y) for y in moved[c][1:]])]
    attempt('partition: a word moved to another class', 'two compatible words in one class', write('partitions.txt', [' '.join(p) for p in moved]))

    # ---- part A: formula ----
    a = cnf['a'][1:]
    extra = ' '.join(str(-x - 1) for x in S) + ' 0'
    h1 = R.class_vars(1, 5)
    attempt('A, formula: an extra clause forbidding a set that was not verified', 'none of the verified sets', formula('a', a + [extra]))
    attempt('A, formula: a unit clause "this class is not empty"', 'a/formula.cnf unjustified clause', formula('a', a + [f'-{h1} 0']))
    attempt('A, formula: a clause that allows only three empty classes', 'a/formula.cnf unjustified clause', formula('a', a + [f'-{h1 - 5 + 3} -{h1} 0']))
    H = sorted(int(c_.split()[0]) - 1 for c_ in a if len(c_.split()) == 2 and 0 < int(c_.split()[0]) <= R.N3)
    other = next(w for w in range(R.N3) if w not in H)
    attempt('A, formula: one more word declared part of H (then the targets of part B include no shape)', 'none of the verified sets',
            formula('a', a + [f'{other + 1} 0']))
    attempt('A, formula: a clause dropped, header unchanged', 'a/formula.cnf header', write('a/formula.cnf', cnf['a'][:-1]))

    # ---- part B: phase and seeds ----
    ph_other = sorted(set(range(R.N1)) - set(phase))
    attempt('B, phase: one word replaced by a word of the other set', 'not every other word of the cycle',
            write('b/phase.txt', [' '.join(map(str, sorted(phase[1:] + ph_other[:1])))]))
    attempt('B, phase: the other set of 17 words', 'a seed image survives', write('b/phase.txt', [' '.join(map(str, ph_other))]))
    k = next(k for k, s in enumerate(seeds_b) if s[-1] >= R.N3 and not R.impossible(lib, fam_b([i for i in s if i < R.N3])))
    cut = [i for i in seeds_b[k] if i < R.N3]
    attempt('B, seed: the words of P dropped from a seed', 'a seed image survives',
            write('b/seeds.txt', [' '.join(map(str, cut if j == k else s)) for j, s in enumerate(seeds_b)]))
    k = next(k for k, s in enumerate(seeds_b) if s[-1] < R.N3 and len(s) > 3)
    attempt('B, seed: a word number out of range', 'numbers out of range',
            write('b/seeds.txt', [' '.join(map(str, s[:-1] + [R.N3 + 17] if j == k else s)) for j, s in enumerate(seeds_b)]))

    # ---- part B: formula ----
    b = cnf['b'][1:]
    first = lambda t: R.N3 < t < R.class_vars(1, 0) and (t - R.N3 - 1) % 5 == 0
    n_index = next(n for n, c_ in enumerate(b) if len(c_.split()) > 2 and all(first(int(t)) for t in c_.split()[:-1]))
    named = [int(t) for t in b[n_index].split()[:-1]]
    units = sorted(-int(c_.split()[0]) for c_ in b if len(c_.split()) == 2 and int(c_.split()[0]) < -R.N3)
    assert len(named) == 8 and len(units) == 32
    free = next(R.class_vars(0, j) for j in range(R.NCLASS) if R.class_vars(0, j) not in named + units)
    attempt('B, formula: a unit clause on a class outside columns 1 to 4', 'outside columns 1 to 4', formula('b', b + [f'-{free} 0']))
    attempt('B, formula: a unit clause on a class named in N', 'outside columns 1 to 4', formula('b', b + [f'-{named[0]} 0']))
    attempt('B, formula: a unit clause on a class of the second partition', 'unjustified unit clause', formula('b', b + [f'-{h1} 0']))
    attempt('B, formula: a second clause of kind N', 'more than one clause of kind N', formula('b', b + [f'{named[0]} {named[1]} 0']))
    without = b[:n_index] + b[n_index + 1:]
    attempt('B, formula: N names one class fewer', 'do not cover the first partition', formula('b', without + [' '.join(map(str, named[1:])) + ' 0']))
    # the class reached from the first named class by one rotation by two steps (column 1 of its cycle)
    classes0 = [tuple(int(t) for t in p[1:]) for p in parts if p[0] == '0']
    two = next(p for p in R.G['perms'] if not p[3] and p[4] == 2)
    nxt = classes0.index(tuple(sorted(two[1][i] for i in classes0[(named[0] - R.N3 - 1) // 5])))
    attempt('B, formula: N names the next class of one cycle instead', 'outside columns 1 to 4',
            formula('b', without + [' '.join(map(str, sorted([R.class_vars(0, nxt)] + named[1:]))) + ' 0']))
    attempt('B, formula: N removed', 'clause N is missing', formula('b', without))
    attempt('B, formula: a unit clause "this word is in the family"', 'b/formula.cnf unjustified clause', formula('b', b + [f'{H[0] + 1} 0']))
    attempt('B, formula: a clause that allows only three empty classes', 'b/formula.cnf unjustified clause', formula('b', b + [f'-{h1 - 5 + 3} -{h1} 0']))
    attempt('B, formula: an extra clause forbidding a set that was not verified', 'none of the verified sets', formula('b', b + [extra]))
    # a target with one word removed that then includes no shape
    shapes = {frozenset(p[1][i] for i in H) for p in R.G['perms']}
    t_index = next(n for n, c_ in enumerate(b) if len(c_.split()) == 37 and all(int(t) < 0 for t in c_.split()[:-1]))
    target = [int(t) for t in b[t_index].split()[:-1]]
    drop = next(t for t in target if not any(s <= {-u - 1 for u in target if u != t} for s in shapes))
    attempt('B, formula: a target with one word removed, so that it includes no shape', 'none of the verified sets',
            formula('b', b[:t_index] + [' '.join(str(t) for t in target if t != drop) + ' 0'] + b[t_index + 1:]))
    attempt('B, formula: a clause dropped, header unchanged', 'b/formula.cnf header', write('b/formula.cnf', cnf['b'][:-1]))

    # ---- proofs ----
    if not all(os.path.exists(p) for p in real.values()):
        print('proof files not found: the proof tests are skipped')
    else:
        def truncated(src_path):
            def f(path):
                size = 0
                with lzma.open(src_path, 'rb') as src:
                    while src.read(1 << 22):
                        size = src.tell()
                with lzma.open(src_path, 'rb') as src, lzma.open(path, 'wb', preset=0) as dst:
                    left = size * 6 // 10
                    while left > 0:
                        block = src.read(min(1 << 22, left))
                        dst.write(block[:block.rfind(b'\n') + 1] if left <= len(block) else block)
                        left -= len(block)
            return f

        def link(src_path):
            return lambda path: os.symlink(os.path.abspath(src_path), path)
        attempt('proof A: only the first 60 %', 'the proof was rejected', lambda data: None, proofs={'a': truncated(real['a'])})
        attempt('proof B: only the first 60 %', 'the proof was rejected', lambda data: None, proofs={'b': truncated(real['b'])})
        attempt('proofs: the two files exchanged', 'the proof was rejected', lambda data: None, proofs={'a': link(real['b']), 'b': link(real['a'])})
        attempt('proof A: checked against the formula with its first clause removed', 'the proof was rejected', formula('a', a[1:]), proofs={})
        attempt('proof B: checked against the formula with its first clause removed', 'the proof was rejected', formula('b', b[1:]), proofs={})

    bad = [n for n, ok in results if not ok]
    print()
    print(f'ALL {len(results)} TAMPERED INPUTS WERE REJECTED.' if not bad else f'NOT REJECTED AS EXPECTED: {bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
