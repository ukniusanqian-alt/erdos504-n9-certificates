#!/usr/bin/env python3
"""Negative tests for run_324.py: damaged inputs must be rejected, and for the stated reason.

    python3 verify/tamper_324.py [--data data324] [--build build] [--jobs N]

The pool of certificates is checked once; then single branches are re-run on damaged copies.  A test counts
only if the run is rejected with the expected message (a rejection for another reason is reported as a failure
of the test).  Which tests exist depends on the kinds of certificates in the data directory: the tests of
cross-layer certificates and of sets excluded at a stage need `--data data323`.
"""
import argparse, hashlib, json, lzma, os, shutil, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_324 as R


def main():
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data324'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    args = ap.parse_args()
    args.proofs, args.no_proofs = '', True
    R.ARGS = args
    R.FAMILY = R.discover(args.data)[0]
    os.makedirs(args.build, exist_ok=True)
    R.build_tools()
    real = args.data
    R.load_pool(args.jobs)
    good = dict(R.POOL)
    results = []

    def stages(g):
        return json.loads(open(os.path.join(real, f'b{g}', 'chain.json'), encoding='ascii').read())['stages']

    def first(g, key):
        """Index of the first stage of branch g that has certificates of this kind (None if there is none)."""
        return next((st['dir'] for st in stages(g) if st.get(key)), None)

    def earliest(key):
        have = [g for g in sorted(R.FAMILY) if first(g, key) is not None]
        return min(have, key=lambda g: int(first(g, key))) if have else None

    def attempt(name, g, damage, expect, pool_damage=None, limit=3_000_000):
        R.LIMIT = limit                     # a search that does not finish within this counts as a failure anyway
        with tempfile.TemporaryDirectory(dir=args.build) as tmp:
            shutil.copytree(os.path.join(real, f'b{g}'), os.path.join(tmp, f'b{g}'))
            if damage:
                damage(os.path.join(tmp, f'b{g}'))
            R.POOL.clear()
            R.POOL.update(good)
            if pool_damage:
                pool_damage()
            args.data = tmp
            _, ok, text = R.run_branch(g)
            args.data = real
        last = text.splitlines()[-1].strip()
        fine = not ok and any(e in last for e in expect)
        results.append((name, fine))
        verdict = 'rejected' if fine else 'ACCEPTED (BAD)' if ok else 'REJECTED FOR ANOTHER REASON (BAD)'
        print(f'{verdict}: {name}  [g = {g}]\n      {last[:200]}', flush=True)

    def edit(path, f):
        rows = open(path, encoding='ascii').read().splitlines()
        open(path, 'w', encoding='ascii').write('\n'.join(f(rows)) + '\n')

    def survivor(g, b):
        """A direction of stage 0 that no certificate drops and no recorded elimination (or its images) touches,
        for a pair that no certificate forbids."""
        VD, gone, pairs = set(), set(), set()
        for x, y, d, cost in good['prices']:
            if cost < g * R.Q:
                VD |= R.dir_images(x, y, d)
        for st in json.loads(open(os.path.join(b, 'chain.json')).read())['stages']:
            for i, j, k in R.readints(os.path.join(b, st['dir'], 'plain.txt')):
                gone |= R.dir_images(i, j, k)
        for X in [x for x in good['seeds'] if len(x) == 2] + [X for X, cost in good['covers'] if len(X) == 2 and cost < g * R.Q]:
            pairs |= R.J.images(X)
        T = R.Table()
        return next((i, j, k) for i in range(R.nV) for j in range(i + 1, R.nV) for k in range(R.P)
                    if T.get(i, j) >> k & 1 and (i, j) not in pairs and (i, j, k) not in VD and (i, j, k) not in gone)

    A = min(R.FAMILY)                       # the branch with the fewest stages comes first in both data sets

    # 1. a claimed direction drop that no certificate supports
    def t1(b):
        i, j, k = survivor(A, b)
        edit(os.path.join(b, '0', 'drops.txt'), lambda rows: rows + [f'{i} {j} {k}'])
    attempt('direction drop without certificate', A, t1, ['no checked certificate for a claimed drop'])

    # 2. an elimination record for a direction that was never eliminated
    def t2(b):
        i, j, k = survivor(A, b)
        edit(os.path.join(b, '0', 'plain.txt'), lambda rows: [f'{i} {j} {k}'] + rows)
    attempt('elimination record for a direction that was never eliminated', A, t2, ['direction cannot be eliminated'])

    # 3. a clause that nothing justifies (the recorded hash is updated, so only the audit can catch it)
    def t3(b):
        i, j, k = survivor(A, b)
        meta = json.loads(open(os.path.join(b, 'chain.json')).read())
        blob = lzma.open(os.path.join(b, 'input.cnf.xz'), 'rb').read().splitlines()
        head = blob[0].split()
        head[3] = str(int(head[3]) + 1).encode()
        blob = [b' '.join(head)] + blob[1:] + [f'-{i + 1} -{j + 1} 0'.encode()]
        data = b'\n'.join(blob) + b'\n'
        with lzma.open(os.path.join(b, 'input.cnf.xz'), 'wb', preset=1) as f:
            f.write(data)
        meta['cnf_sha256'] = hashlib.sha256(data).hexdigest()
        open(os.path.join(b, 'chain.json'), 'w').write(json.dumps(meta))
    attempt('extra clause forbidding a pair of words that nothing forbids', A, t3, ['clause without justification'])

    # 4. certificates withheld: all covers that need more than two anchors
    def p4():
        R.POOL['covers'] = [c for c in good['covers'] if len(c[0]) <= 2]
    attempt('covers with three or more anchors withheld', A, None, ['direction cannot be eliminated', 'clause without justification'], p4)

    # 5. fixed-direction certificates withheld
    def p5():
        R.POOL['prices'] = good['prices'][::2]
    attempt('every second fixed-direction certificate withheld', A, None, ['no checked certificate for a claimed drop'], p5)

    # 6. a projection record extended by all remaining words (not all of them can be excluded)
    def others(i, j, xs):
        return [x for x in range(R.nV) if x not in xs and x != i and x != j and R.plus[i] & R.minus[x] and R.plus[j] & R.minus[x]]

    B = max((g for g in R.FAMILY if stages(g)[0]['project'] and first(g, 'local') is not None), default=None)
    if B is not None:
        def t6(b):
            def f(rows):
                i, j, xs = json.loads(rows[0])
                return [json.dumps([i, j, xs + others(i, j, xs)])] + rows[1:]
            edit(os.path.join(b, '0', 'project.jsonl'), f)
        attempt('projection record extended by all remaining words', B, t6, ['third word cannot be excluded'])

        # 7. a local-fact record extended in the same way
        def t7(b):
            def f(rows):
                i, j, k, xs = json.loads(rows[0])
                return [json.dumps([i, j, k, xs + others(i, j, xs)])] + rows[1:]
            edit(os.path.join(b, first(B, 'local'), 'local.jsonl'), f)
        attempt('local-fact record extended by all remaining words', B, t7, ['local fact does not hold'])

    def uncover(rows, t):
        """The weighted rows without the five-flip word t."""
        return [r for r in ([row[0]] + [w for w in row[1:] if w != t] for row in rows) if len(r) > 1]

    # 8-9. cross-layer certificates: five-flip words declared excluded that cannot all be; a cover made too thin
    C = earliest('cross')
    if C is not None:
        path = os.path.join(first(C, 'cross'), 'cross.jsonl')

        def t8(b):
            def f(rows):
                out = []
                for row in rows:                  # every record: all covered words declared excluded, no cover left
                    i, j, k, xs, cov = json.loads(row)
                    out.append(json.dumps([i, j, k, xs + sorted({w for r in cov for w in r[1:]}), []]))
                return out
            edit(os.path.join(b, path), f)
        attempt('cross-layer certificates: all covered five-flip words declared excluded', C, t8, ['five-flip word cannot be excluded'], limit=20_000_000)

        def t9(b):
            def f(rows):
                i, j, k, xs, cov = json.loads(rows[0])
                cov.remove(max(cov, key=lambda r: r[0] * (len(r) - 2)))
                return [json.dumps([i, j, k, xs, cov])] + rows[1:]
            edit(os.path.join(b, path), f)
        attempt('cross-layer certificate: a row of the cover deleted', C, t9, ['cross-layer certificate too expensive'], limit=20_000_000)

    # 10-11. sets excluded at a stage: a proper subset claimed instead; a five-flip word removed without reason
    D = earliest('sets')
    if D is not None:
        def find(test):
            """(file, line number, record) of the first record of branch D, in stage order, that passes test."""
            for st in stages(D):
                if st.get('sets'):
                    path = os.path.join(st['dir'], 'sets.jsonl')
                    for n, line in enumerate(open(os.path.join(real, f'b{D}', path), encoding='ascii')):
                        if test(json.loads(line)):
                            return path, n, json.loads(line)
            return None

        def swap(found, rec):
            def damage(b):
                def f(rows):
                    rows[found[1]] = json.dumps(rec)
                    return rows
                edit(os.path.join(b, found[0]), f)
            return damage

        plain = find(lambda r: len(r) == 1 and len(r[0]) >= 3)
        if plain is not None:
            attempt('set excluded at a stage: one word left out', D, swap(plain, [plain[2][0][:-1]]), ['set survives filtering'], limit=20_000_000)
        priced = find(lambda r: len(r) == 3)
        if priced is not None:
            X, ban, cov = priced[2]
            t = cov[0][1]
            attempt('set excluded at a stage: one more five-flip word declared excluded', D, swap(priced, [X, ban + [t], uncover(cov, t)]),
                    ['removal not justified'], limit=20_000_000)

    # damaged certificates are rejected when the pool is read
    cover = json.loads(next(line for line in open(os.path.join(real, 'pool', 'covers.jsonl'), encoding='ascii') if line.startswith('[1,')))
    kind, X, removed, rows = cover
    Xs = tuple(sorted(X))
    t = next(t for row in rows for t in row[1:] if not R.J.unlab(Xs + (R.nV + t,)))      # a word the anchors do not exclude
    merged = [[rows[0][0]] + rows[0][1:] + [w for w in rows[1][1:] if w not in rows[0][1:]]] + rows[2:]
    for name, obj in (('cover: a five-flip word removed without reason', [kind, X, removed + [t], uncover(rows, t)]),
                      ('cover: two rows merged', [kind, X, removed, merged])):
        try:
            R.check_cover(json.dumps(obj))
            results.append((name, False))
            print(f'ACCEPTED (BAD): {name}', flush=True)
        except Exception as e:
            results.append((name, True))
            print(f'rejected: {name}\n      {str(e)[:160]}', flush=True)

    bad = [n for n, ok in results if not ok]
    print()
    print(f'ALL {len(results)} TAMPERED INPUTS WERE REJECTED.' if not bad else f'NOT REJECTED AS EXPECTED: {bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
