#!/usr/bin/env python3
"""Re-verify everything:  T(17) <= 326, i.e. a TBConfig of width 17 has at most 326 points.

    python3 verify/run_all.py [--data data] [--proofs proofs] [--build build] [--jobs N] [--no-proofs]

Needs Python 3.8+ (standard library only), a C compiler (`cc`) and about 2 GB of RAM.
`xz` is used for decompression when available, otherwise Python's lzma module.

For every formula the script (1) re-checks all certificate data with its own decision procedure,
(2) writes the CNF, (3) checks the LRAT proof of unsatisfiability with the RUP checker in rup.c.
The SHA-256 values below are those of the formulas the published proofs refer to; a mismatch means the
proof would not fit anyway, so they only serve as early, readable diagnostics.
"""
import argparse, hashlib, itertools, lzma, multiprocessing, os, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import words, orbit5, cross, branch_a, branch_b

EXPECTED = {
    'f3k134': '3531c405a014b8096df20b3e8493ab1eea73388b96e19125be414ff6b1059876',
    'f5k156': '86a82ce5beaec32b4f5b6474f7d97c5674f05ec65b48ba1026a50afbff8ea916',
    'f7k24': '72cd5071aea3bdd32139ab3ffecc2c5723c29a811c801a18e47faf2745836a84',
    'f7k23-154': '57fecb7a0126d86138d72c69f531f2a8a0584fbb26ee07535e0bc1dedc86674f',
    'half': '848095a8667c578ce416b348b1997445a4cf9acc0e2de0537a814d45f0d2c580',
}
MEANING = {
    'f3k134': 'three-flip layer has at most 133 words',
    'f5k156': 'five-flip layer has at most 155 words',
    'f7k24': 'seven-flip layer has at most 23 words',
    'f7k23-154': 'five-flip layer >= 154  =>  seven-flip layer <= 22',
    'half': 'five-flip layer >= 155  =>  seven-flip layer <= 21',
}


class SerialPool:
    """Stand-in for multiprocessing.Pool when --jobs 1 is requested or fork is unavailable."""

    def map(self, f, xs, chunksize=1):
        return [f(x) for x in xs]

    def imap(self, f, xs, chunksize=1):
        return (f(x) for x in xs)

    def map_async(self, f, xs, chunksize=1):
        res = [f(x) for x in xs]

        class R:
            def get(self_inner):
                return res
        return R()

    def close(self):
        pass

    def join(self):
        pass


def make_pool(jobs):
    if jobs <= 1 or 'fork' not in multiprocessing.get_all_start_methods():
        return SerialPool()
    return multiprocessing.get_context('fork').Pool(jobs)


def layer_one():
    """One-flip layer: exact maximum pairwise-compatible family among the 34 one-flip words."""
    W = words.all_words(1)
    n = len(W)
    pl = [words.plus_mask(w) for w in W]
    mi = [words.minus_mask(w) for w in W]
    adj = [[i != j and (pl[i] & mi[j]) != 0 for j in range(n)] for i in range(n)]
    best = [0]

    def ext(size, cand):
        best[0] = max(best[0], size)
        for k, v in enumerate(cand):
            if size + len(cand) - k <= best[0]:
                return
            ext(size + 1, [u for u in cand[k + 1:] if adj[v][u]])

    ext(0, list(range(n)))
    assert n == 34 and best[0] == 17
    print(f'  one-flip layer: {n} words, largest pairwise compatible family has {best[0]} words', flush=True)
    return best[0]


def check_proof(rup, cnf, proof):
    if not os.path.exists(proof):
        return None
    p = subprocess.Popen([rup, cnf], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    xz = shutil.which('xz')
    if xz:
        with open(proof, 'rb') as src:
            d = subprocess.Popen([xz, '-dc'], stdin=src, stdout=p.stdin)
            d.wait()
        ok_dec = d.returncode == 0
    else:
        with lzma.open(proof, 'rb') as src:
            while True:
                block = src.read(1 << 20)
                if not block:
                    break
                p.stdin.write(block)
        ok_dec = True
    p.stdin.close()
    out = p.stdout.read().decode().strip()
    code = p.wait()
    print('   ', out, flush=True)
    return ok_dec and code == 0 and out.startswith('VERIFIED')


def main():
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data'))
    ap.add_argument('--proofs', default=os.path.join(root, 'proofs'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    ap.add_argument('--no-proofs', action='store_true', help='only rebuild the formulas and re-check the certificates')
    args = ap.parse_args()
    os.makedirs(args.build, exist_ok=True)
    t0 = time.time()
    sha = {}

    def cnf(name):
        return os.path.join(args.build, name + '.cnf')

    print('[0] self-test of the decision procedure', flush=True)
    cross.self_test()
    print('[1] layer caps', flush=True)
    layer_one()
    lay = os.path.join(args.data, 'layers')
    sha['f3k134'] = words.build(3, 134, os.path.join(lay, 'learn_3_134.txt'), cnf('f3k134'))
    base5 = cnf('f5k156') + '.base'
    words.build(5, 156, os.path.join(lay, 'learn_5_156.txt'), base5)
    log = []
    excl, values = orbit5.excluded_words(os.path.join(args.data, 'orbit5'), log)
    open(os.path.join(args.build, 'orbit5.log'), 'w').write('\n'.join(log) + '\n')
    print(f'  five-flip layer: 20 orbits ({len(excl)} words) excluded when 156 words are chosen; '
          f'{len(values)} cover certificates, largest value {max(values)} < {156 * 10 ** 8}', flush=True)
    rows = open(base5, encoding='ascii').read().splitlines()
    os.remove(base5)
    head = rows[0].split()
    units = ['-%d 0' % (i + 1) for i in excl]
    head[3] = str(len(rows) - 1 + len(units))
    blob = ('\n'.join([' '.join(head)] + units + rows[1:]) + '\n').encode()
    open(cnf('f5k156'), 'wb').write(blob)
    sha['f5k156'] = hashlib.sha256(blob).hexdigest()
    sha['f7k24'] = words.build(7, 24, os.path.join(lay, 'learn_7_24.txt'), cnf('f7k24'))

    print('[2] inputs shared by the two cross-layer branches', flush=True)
    pool = make_pool(args.jobs)
    common = cross.verify_common(args.data, pool)
    print('[3] branch A (five-flip >= 154  =>  seven-flip <= 22)', flush=True)
    sha['f7k23-154'] = branch_a.build(args.data, cnf('f7k23-154'), common)
    print('[4] branch B (five-flip >= 155  =>  seven-flip <= 21)', flush=True)
    known, graphs = branch_b.build(args.data, cnf('half'), pool, common)
    pool.close()
    pool.join()
    pool = make_pool(args.jobs)            # forked after the quotation tables were filled in
    sha['half'] = branch_b.finish(args.data, cnf('half'), pool, known, graphs)
    pool.close()
    pool.join()

    print('[5] formulas', flush=True)
    ok = True
    for name in EXPECTED:
        match = sha[name] == EXPECTED[name]
        ok &= match
        print(f'  {name}.cnf  sha256 {sha[name]}  {"as published" if match else "DIFFERS FROM PUBLISHED " + EXPECTED[name]}', flush=True)
    print(f'  certificates and formulas done in {time.time() - t0:.0f} s', flush=True)

    results = {}
    if not args.no_proofs:
        print('[6] proofs of unsatisfiability (LRAT, RUP steps only)', flush=True)
        rup = os.path.join(args.build, 'rup')
        subprocess.run(['cc', '-std=gnu11', '-O2', '-o', rup, os.path.join(HERE, 'rup.c')], check=True)
        for name in EXPECTED:
            print(f'  {name}: {MEANING[name]}', flush=True)
            results[name] = check_proof(rup, cnf(name), os.path.join(args.proofs, name + '.lrat.xz'))
            if results[name] is None:
                print('    proof file not found, skipped', flush=True)
    print()
    if not args.no_proofs and all(results.get(n) for n in EXPECTED) and ok:
        print('ALL CHECKS PASSED.')
        print('Layers: 17, 133, and (five-flip, seven-flip) in {<=153 & <=23, 154 & <=22, 155 & <=21}: at most 176.')
        print('Hence a width-17 configuration has at most 17 + 133 + 176 = 326 points.')
        return 0
    if args.no_proofs and ok:
        print('Certificates re-checked and formulas rebuilt as published; proofs not checked (--no-proofs).')
        return 0
    print('NOT VERIFIED: see messages above.')
    return 1


if __name__ == '__main__':
    sys.exit(main())
