"""Branch B: if the five-flip layer has at least 155 words, the seven-flip layer has at most 21 words.

All cross-layer certificates are used under the hypothesis "five-flip layer >= 155" (cost strictly below 155*Q).
Three further kinds of certificates appear here:

* fork certificates (pairs/pair-*.json): two seven-flip anchors x, y; a branching tree over five-flip words
  ("word p present" / "word p absent") whose leaves are weighted clique covers;
* five-layer trees (pairs/tree-*.json, phase5/tree-*.json): the same idea with explicit removal lists;
* seven-layer trees (graphs/*.json): two seven-flip anchors a; branching over further seven-flip words; every leaf
  is a weighted cover showing that fewer than 22 seven-flip words can be chosen.  They prove statements
        "no admissible set S of seven-flip words with |S| >= 22 contains the pair a",
  where admissible means: S is part of a configuration whose five-flip layer has >= 155 words.  Tree number i may
  use the pairs proved by trees 1..i-1 (and all earlier forbidden sets of size 2, 3, 4), never its own or later
  ones, so there is no circularity: all statements concern the same S.

Final formula: 22 words chosen in the seven-flip layer (408 variables, 272 slots, hole budget 52, prefix bounds),
all verified forbidden sets that have no proper forbidden subset, and a lexicographic symmetry break for the
half turn w -> complement (which maps word i to word 407-i, permutes the slots inside every cut, and maps the
forbidden family to itself, so it preserves every other constraint).
"""
import os, json, hashlib, itertools
import words, cross as J

nV, n5, Q = J.nV, J.n5, J.Q
unlab = J.unlab
ints = J.ints
KN = None          # forbidden sets of size 2..4 a seven-layer tree may quote
PRIOR = None       # for the pairs proved by seven-layer trees: index of the tree proving it


def check_tree(job):
    path, seven, step = job
    a, gone, tree = json.loads(open(path).read())
    assert len(a) == 2 and ints(a) and 0 <= a[0] < a[1] < nV
    target = 22 if seven else 155
    st = {'search': 0, 'quoted': 0, 'leaves': 0}

    def dead(X):
        X = tuple(sorted(X))
        if seven:
            for k in (2, 3, 4):
                for w in itertools.combinations(X, k):
                    if w in KN and (k > 2 or PRIOR.get(w, 0) < step):
                        st['quoted'] += 1
                        return True
        st['search'] += 1
        return unlab(X)

    def shift(t):                      # five-layer trees store five-flip words with indices 0..2243
        if t[0] in ('L', 'cover'):
            return [t[0], [[w, *[nV + i for i in g]] for w, *g in t[1]]]
        x, g, u, v = t
        return [x + nV, [z + nV for z in g], shift(u), shift(v)]

    if not seven:
        tree = shift(tree)
        gone = [z + nV for z in gone]

    def walk(X, L, t):
        if t[0] in ('L', 'cover'):
            st['leaves'] += 1
            cov = {}
            c = Q * (len(X) if seven else len(X) - 2)
            for row in t[1]:
                w, *vs = row
                assert ints(row) and w > 0 and len(vs) == len(set(vs)) and set(vs) <= L, ('bad row', path)
                c += w
                for v in vs:
                    cov[v] = cov.get(v, 0) + w
                for i, j in itertools.combinations(vs, 2):
                    assert dead(X + [i, j]), ('two row members can coexist', path, X, i, j)
            c += sum(Q - min(Q, cov.get(i, 0)) for i in L)
            assert c < target * Q, ('cost too high', path, c)
            return c
        x, g, yes, no = t
        assert type(x) is int and x in L
        c1 = walk(X, L - {x}, no)
        L2 = L - {x}
        assert ints(g) and len(g) == len(set(g)) and set(g) <= L2
        for v in g:
            assert dead(X + [x, v]), ('removal not justified', path, X, x, v)
        return max(c1, walk(X + [x], L2 - set(g), yes))

    L0 = (set(range(nV)) - set(a)) if seven else set(range(nV, nV + n5))
    assert ints(gone) and len(gone) == len(set(gone)) and set(gone) <= L0
    for v in gone:
        assert dead(list(a) + [v]), ('initial removal not justified', path, v)
    c = walk(list(a), L0 - set(gone), tree)
    return path, list(a), c, st


def check_fork(path):
    (x, y), rm, tree = json.loads(open(path).read())
    assert ints([x, y]) and 0 <= x < nV and 0 <= y < nV and x != y
    assert ints(rm) and len(rm) == len(set(rm)) and all(0 <= i < n5 for i in rm)
    for i in rm:
        assert unlab(tuple(sorted((x, y, nV + i)))), ('exclusion does not hold', path, i)

    def bad(i, j):
        return unlab(tuple(sorted((x, y, nV + i, nV + j))))

    top = [0]

    def rows(L, t, c):
        if type(t[0]) is int:
            p, r, s = t
            assert p in L
            left = L - {p}
            rows({u for u in left if not bad(p, u)}, r, c + Q)      # p present
            rows(left, s, c)                                        # p absent
            return
        cov = {}
        for row in t:
            w, *z = row
            assert ints(row) and w > 0 and len(z) == len(set(z)) and all(0 <= i < n5 for i in z)
            z = [i for i in z if i in L]
            for i, j in itertools.combinations(z, 2):
                assert bad(i, j), ('two row members can coexist with the anchors', path, i, j)
            c += w
            for i in z:
                cov[i] = cov.get(i, 0) + w
        c += sum(max(Q - cov.get(i, 0), 0) for i in L)
        assert c < 155 * Q, ('cost too high', path, c)
        top[0] = max(top[0], c)

    rows(set(range(n5)) - set(rm), tree, 0)
    return path, sorted((x, y)), top[0]


def cover155(path):
    X, cost = J.cover_cert(path)
    assert cost < 155 * Q, ('cost too high', path, cost)
    return X, cost


def _files(d, prefix='', suffix='.json'):
    return [os.path.join(d, p) for p in sorted(os.listdir(d)) if p.startswith(prefix) and p.endswith(suffix)]


def build(data, out, pool, common):
    """Verify every certificate of branch B and write the final CNF.  Returns its SHA-256."""
    global KN, PRIOR
    B = os.path.join(data, 'branchB')
    pure, certs = common
    known = set(pure)
    for X, cost in certs:
        assert cost < 155 * Q
        known |= J.images(X)
    assert len(known) == 337926, len(known)
    tri = _files(os.path.join(B, 'triangles'))
    for X, cost in pool.imap(cover155, tri, chunksize=2):
        known |= J.images(X)
    forks = _files(os.path.join(B, 'pairs'), 'pair-')
    old_trees = _files(os.path.join(B, 'pairs'), 'tree-')
    new_trees = _files(os.path.join(B, 'phase5'), 'tree-')
    r1 = pool.map_async(check_fork, forks, chunksize=1)
    r2 = pool.map_async(check_tree, [(p, False, 0) for p in old_trees + new_trees], chunksize=1)
    seeds = pool.map(J.pure_seed, open(os.path.join(B, 'progress', 'extra.txt')).read().splitlines(), chunksize=4)
    cuts = pool.map(cover155, _files(os.path.join(B, 'progress', 'cuts')), chunksize=2)
    fr = r1.get()
    tr = r2.get()
    for path, a, c in fr:
        known |= J.images(a)
    for h in seeds:
        known |= J.images(h)
    for X, cost in cuts:
        known |= J.images(X)
    for path, a, c, st in tr:
        known |= J.images(a)
    print(f'  {len(tri)} three-anchor covers, {len(fr)} fork certificates (max cost {max(c for _, _, c in fr)}), '
          f'{len(tr)} five-layer trees with {sum(t[3]["leaves"] for t in tr)} leaves (max cost {max(t[2] for t in tr)}), '
          f'{len(seeds)} seeds, {len(cuts)} covers -> {len(known)} forbidden sets', flush=True)
    assert len(known) == 360672, len(known)
    graphs = _files(os.path.join(B, 'graphs'))
    KN = {s for s in known if 2 <= len(s) <= 4}
    PRIOR = {}
    for step, g in enumerate(graphs, 1):
        a = json.loads(open(g).read())[0]
        for im in J.images(a):
            assert im not in KN, ('pair proved twice', g)
            PRIOR[im] = step
    KN |= set(PRIOR)
    # KN and PRIOR are module globals; the worker pool for the trees must be created after this point
    return known, graphs


def finish(data, out, pool, known, graphs):
    B = os.path.join(data, 'branchB')
    gr = pool.map(check_tree, [(g, True, i) for i, g in enumerate(graphs, 1)], chunksize=1)
    for path, a, c, st in gr:
        known |= J.images(a)
    tot = {k: sum(t[3][k] for t in gr) for k in ('search', 'quoted', 'leaves')}
    print(f'  {len(gr)} seven-layer trees, {tot["leaves"]} leaves, max cost {max(t[2] for t in gr)} (< {22 * Q}), '
          f'{tot["search"]} searches, {tot["quoted"]} quotations -> {len(known)} forbidden sets', flush=True)
    assert len(known) == 375615, len(known)
    extra = []
    cfiles = []
    for folder in ('main', 'alternate'):
        extra += open(os.path.join(B, folder, 'extra.txt')).read().splitlines()
        cfiles += _files(os.path.join(B, folder, 'cuts'))
    seeds = pool.map(J.pure_seed, extra, chunksize=2)
    cuts = pool.map(cover155, cfiles, chunksize=2)
    for h in seeds:
        known |= J.images(h)
    for X, cost in cuts:
        known |= J.images(X)
    assert len(known) == 379083, len(known)
    # drop sets containing a smaller forbidden set (fewer clauses only weaken the formula)
    keep = set()
    for x in sorted(known, key=lambda t: (len(t), t)):
        if not any(u in keep for k in range(2, len(x)) for u in itertools.combinations(x, k)):
            keep.add(x)
    for mp in (J.MAPS[1], J.MAPS[17], J.MAPS[34]):          # rotation by 1, half turn, a reflection
        for x in keep:
            assert tuple(sorted(mp[i] for i in x)) in keep
    print(f'  {len(seeds)} more seeds, {len(cuts)} more covers -> {len(known)} forbidden sets, {len(keep)} minimal', flush=True)
    base_path = out + '.base'
    words.build(7, 22, '-', base_path, quiet=True)
    rows = open(base_path, encoding='ascii').read().splitlines()
    os.remove(base_path)
    var = int(rows[0].split()[2])
    body = rows[1:]
    assert all((words.FULL ^ w) == J.V[407 - i] for i, w in enumerate(J.V)), 'half turn is not i -> 407 - i'
    lex = []
    pre = []
    for i in range(1, 205):                 # x_1 x_2 ... x_204  >=lex  x_408 x_407 ... x_205
        l, r = i, 409 - i
        lex.append(pre + [l, -r])
        if i < 204:
            var += 1
            lex.append(pre + [l, r, var])
            lex.append(pre + [-l, -r, var])
            pre = [-var]
    bans = [' '.join([*(str(-1 - v) for v in h), '0']) for h in sorted(keep)]
    allc = body + bans + [' '.join(map(str, c)) + ' 0' for c in lex]
    blob = ('p cnf %d %d\n' % (var, len(allc)) + '\n'.join(allc) + '\n').encode()
    open(out, 'wb').write(blob)
    print(f'  formula: {var} variables, {len(allc)} clauses', flush=True)
    return hashlib.sha256(blob).hexdigest()
