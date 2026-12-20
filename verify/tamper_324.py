#!/usr/bin/env python3
"""Negative tests for run_324.py: damaged inputs must be rejected.

    python3 verify/tamper_324.py [--data data324] [--build build] [--jobs N]

The pool of certificates is checked once; then the smallest branch (g = 151) and a branch with projections and
local facts (g = 155) are re-run on damaged copies.  Every test must end in a rejection.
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
    os.makedirs(args.build, exist_ok=True)
    R.build_tools()
    R.LIMIT = 3_000_000                     # a search that does not finish quickly counts as a failure anyway
    real = args.data
    R.load_pool(args.jobs)
    good = dict(R.POOL)
    results = []

    def attempt(name, g, damage, pool_damage=None):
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
        results.append((name, not ok))
        print(f'{"rejected" if not ok else "ACCEPTED (BAD)"}: {name}\n      {last[:200]}', flush=True)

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

    # 1. a claimed direction drop that no certificate supports
    def t1(b):
        i, j, k = survivor(151, b)
        edit(os.path.join(b, '0', 'drops.txt'), lambda rows: rows + [f'{i} {j} {k}'])
    attempt('direction drop without certificate', 151, t1)

    # 2. an elimination record for a direction that was never eliminated
    def t2(b):
        i, j, k = survivor(151, b)
        edit(os.path.join(b, '0', 'plain.txt'), lambda rows: [f'{i} {j} {k}'] + rows)
    attempt('elimination record for a direction that was never eliminated', 151, t2)

    # 3. a clause that nothing justifies (the recorded hash is updated, so only the audit can catch it)
    def t3(b):
        i, j, k = survivor(151, b)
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
    attempt('extra clause forbidding a pair of words that nothing forbids', 151, t3)

    # 4. certificates withheld: all covers that need more than two anchors
    def p4():
        R.POOL['covers'] = [c for c in good['covers'] if len(c[0]) <= 2]
    attempt('covers with three or more anchors withheld', 151, None, p4)

    # 5. fixed-direction certificates withheld
    def p5():
        R.POOL['prices'] = good['prices'][::2]
    attempt('every second fixed-direction certificate withheld', 151, None, p5)

    # 6. a projection record extended by all remaining words (not all of them can be excluded)
    def others(i, j, xs):
        return [x for x in range(R.nV) if x not in xs and x != i and x != j and R.plus[i] & R.minus[x] and R.plus[j] & R.minus[x]]

    def t6(b):
        def f(rows):
            i, j, xs = json.loads(rows[0])
            return [json.dumps([i, j, xs + others(i, j, xs)])] + rows[1:]
        edit(os.path.join(b, '0', 'project.jsonl'), f)
    attempt('projection record extended by all remaining words', 155, t6)

    # 7. a local-fact record extended in the same way
    def t7(b):
        stage = next(st['dir'] for st in json.loads(open(os.path.join(b, 'chain.json')).read())['stages'] if st['local'])
        def f(rows):
            i, j, k, xs = json.loads(rows[0])
            return [json.dumps([i, j, k, xs + others(i, j, xs)])] + rows[1:]
        edit(os.path.join(b, stage, 'local.jsonl'), f)
    attempt('local-fact record extended by all remaining words', 155, t7)

    # 8-9. damaged certificates are rejected when the pool is read
    cover = json.loads(next(line for line in open(os.path.join(real, 'pool', 'covers.jsonl'), encoding='ascii') if line.startswith('[1,')))
    kind, X, removed, rows = cover
    Xs = tuple(sorted(X))
    t = next(t for row in rows for t in row[1:] if not R.J.unlab(Xs + (R.nV + t,)))      # a word the anchors do not exclude
    without_t = [r for r in ([row[0]] + [w for w in row[1:] if w != t] for row in rows) if len(r) > 1]
    merged = [[rows[0][0]] + rows[0][1:] + [w for w in rows[1][1:] if w not in rows[0][1:]]] + rows[2:]
    for name, obj in (('cover: a five-flip word removed without reason', [kind, X, removed + [t], without_t]),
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
    print('ALL TAMPERED INPUTS WERE REJECTED.' if not bad else f'NOT REJECTED: {bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
