"""Five-flip layer: conditional orbit exclusions.

Claim verified here: if a labelable family F of five-flip words has 156 members, then no member of F lies in
any of 20 specified orbits (out of the 38 orbits of five-flip words under the 68 rotations/reflections).

Argument for one orbit a (given a set `dead` of orbits already excluded; `dead` is closed under the symmetries):
move a member of F in orbit a to the orbit representative i.  All other members lie in
live = {j : orbit(j) not dead, D(i,j) nonempty}.  A certificate is a list of rows (bound, weight, members):
  * bound = 1: the members pairwise cannot coexist with the anchors (incompatible, or an impossible triple with
    an anchor), so F contains at most one of them;
  * bound = r - 1 for a row of r members: the row together with the anchors is unlabelable, so F misses one.
Words not fully covered are topped up by singleton rows.  Then
        Q * |F minus anchors|  <=  sum(bound * weight) + total shortfall,           Q = 10^8,
and if (#anchors) * Q + this sum < 156 * Q there is no such F.
Two-anchor branches (i, j) are refuted first; afterwards j, and its images under the symmetries fixing i, are
removed from `live` before the final one-anchor certificate.
"""
import os, zipfile, json, functools
import words

M, P, K, Q = 17, 34, 156, 10 ** 8
W = words.all_words(5)
n = len(W)
assert n == 2244
idx = {w: i for i, w in enumerate(W)}
plus = [words.plus_mask(w) for w in W]
minus = [words.minus_mask(w) for w in W]
SYM = [(r_, t) for r_ in (False, True) for t in range(P)]


def act(s, w):
    r_, t = s
    return words.rot(words.rev(w) if r_ else w, t)


orbmin = [min(act(s, w) for s in SYM) for w in W]
O = sorted(set(orbmin))
assert len(O) == 38
C = [O.index(x) for x in orbmin]                 # orbit number of every word


def dom(i, j):
    return plus[i] & minus[j]


def bits(m):
    t = 0
    while m:
        if m & 1:
            yield t
        m >>= 1
        t += 1


@functools.lru_cache(maxsize=None)
def mid_impossible(i, j, k):
    """Middle point j: d(i,k) must lie on some Arc(d(i,j), d(j,k)); True if no choice works."""
    target = dom(i, k)
    for u in bits(dom(i, j)):
        for v in bits(dom(j, k)):
            if target & words.ARC[u][v]:
                return False
    return True


@functools.lru_cache(maxsize=None)
def triple_bad(i, j, k):
    return mid_impossible(i, j, k) or mid_impossible(i, k, j) or mid_impossible(j, i, k)


def images(i, j):
    return {idx[act(s, W[j])] for s in SYM if act(s, W[i]) == W[i]}


def unlab(ids):
    return words.unlabelable_masks(tuple((plus[i], minus[i]) for i in ids))


def cover(rows, live, anchors, tag):
    weights = {}
    total = 0
    for bound, v, mem in rows:
        assert bound > 0 and v > 0 and mem and mem == sorted(set(mem)) and set(mem) <= live, tag
        if bound == 1:
            for a in range(len(mem)):
                for b in range(a + 1, len(mem)):
                    j, l = mem[a], mem[b]
                    assert dom(j, l) == 0 or any(triple_bad(x, j, l) for x in anchors), (tag, 'two row members can coexist with the anchors')
        else:
            assert bound == len(mem) - 1, tag
            assert unlab(tuple(anchors) + tuple(mem)), (tag, 'row with anchors is labelable')
        for j in mem:
            weights[j] = weights.get(j, 0) + v
        total += bound * v
    total += sum(max(0, Q - weights.get(j, 0)) for j in live)
    val = len(anchors) * Q + total
    assert val < K * Q, (tag, 'cover too weak', val)
    return val


def txt_rows(data, with_bound):
    out = []
    for line in data.decode().splitlines():
        a = [int(x) for x in line.split()]
        if not a:
            continue
        out.append((a[0], a[1], a[2:]) if with_bound else (1, a[0], a[1:]))
    return out


def live_of(i, dead):
    return {j for j in range(n) if C[j] not in dead and dom(i, j)}


def after_of(i, j, live):
    return {l for l in live if dom(j, l) and not triple_bad(i, j, l)}


def excluded_words(src, log=None):
    """Re-derive the 20 excluded orbits from the certificate archives in `src`.
    Returns (sorted list of excluded word indices, list of all branch values)."""
    dead = set()
    values = []

    def say(*a):
        if log is not None:
            log.append(' '.join(str(x) for x in a))

    # step 1: prune.zip (one anchor, pairwise rows)
    with zipfile.ZipFile(os.path.join(src, 'prune.zip')) as z:
        for name in z.namelist():
            a = int(name.split('.')[0])
            assert 0 <= a < 38 and a not in dead
            i = idx[O[a]]
            live = live_of(i, dead)
            val = cover(txt_rows(z.read(name), False), live, (i,), name)
            values.append(val)
            dead.add(a)
            say('orbit', a, 'representative', i, 'value', val)
    assert dead == {34, 35}, dead
    # step 2: extra.zip (two-anchor branches, then the closing certificate)
    with zipfile.ZipFile(os.path.join(src, 'extra.zip')) as z:
        names = z.namelist()
        for name in [x for x in names if x.startswith('final')]:
            a = int(name[5:-4])
            assert 0 <= a < 38 and a not in dead
            i = idx[O[a]]
            live = live_of(i, dead)
            removed = set()
            for child in [x for x in names if x.startswith(f'sub{a}_')]:
                j = int(child.split('_')[1][:-4])
                assert j in live
                val = cover(txt_rows(z.read(child), True), after_of(i, j, live), (i, j), child)
                values.append(val)
                say('  anchors', i, j, 'value', val)
                removed |= images(i, j)
            val = cover(txt_rows(z.read(name), True), live - removed, (i,), name)
            values.append(val)
            dead.add(a)
            say('orbit', a, 'representative', i, 'value', val)
    assert dead == {34, 35, 36}, dead
    # step 3: fourth.zip (orbit 37)
    with zipfile.ZipFile(os.path.join(src, 'fourth.zip')) as z:
        names = z.namelist()
        i = idx[O[37]]
        live = live_of(i, dead)
        removed = set()
        for child in sorted(x for x in names if x.startswith('branch37_')):
            j = int(child.split('_')[1][:-4])
            assert j in live
            val = cover(txt_rows(z.read(child), True), after_of(i, j, live), (i, j), child)
            values.append(val)
            say('  anchors', i, j, 'value', val)
            removed |= images(i, j)
        val = cover(txt_rows(z.read('last37.txt'), True), live - removed, (i,), 'last37')
        values.append(val)
        dead.add(37)
        say('orbit', 37, 'representative', i, 'value', val)

    # step 4: trees stored as done{a}.zip (rows = [weight, members...], pairwise rows)
    def pair_tree(path, base, expect):
        with zipfile.ZipFile(path) as z:
            tree = json.loads(z.read('nodes.json'))
        first = tree[0][0]
        a = C[first]
        assert a == expect and first == idx[O[a]] and a not in base and base <= dead
        live = live_of(first, base)
        done = False
        for i, j, rows in tree:
            assert i == first and not done and (j == -1 or j in live)
            anchors = (i,) if j == -1 else (i, j)
            active = live if j == -1 else after_of(i, j, live)
            rr = []
            for row in rows:
                assert all(type(x) is int for x in row)
                rr.append((1, row[0], row[1:]))
            val = cover(rr, active, anchors, (path, i, j))
            values.append(val)
            say('  tree', a, i, j, 'value', val)
            if j == -1:
                done = True
            else:
                live -= images(i, j)
        assert done
        return a

    for a in (13, 24):
        assert pair_tree(os.path.join(src, f'done{a}.zip'), {34, 35, 36}, a) == a
        dead.add(a)
        say('orbit', a, 'excluded')
    # step 5: ten.zip (orbit 10: three two-anchor branches, each removing only j itself, then the closing one)
    assert dead == {34, 35, 36, 37, 13, 24}
    i = idx[O[10]]
    live = live_of(i, dead)
    with zipfile.ZipFile(os.path.join(src, 'ten.zip')) as z:
        for j in (60, 1997, 1517):
            assert j in live
            val = cover(txt_rows(z.read(f'branch10_{j}.txt'), True), after_of(i, j, live), (i, j), ('ten', j))
            values.append(val)
            say('  anchors', i, j, 'value', val)
            live.remove(j)
        val = cover(txt_rows(z.read('last10.txt'), True), live, (i,), 'last10')
        values.append(val)
    dead.add(10)
    say('orbit', 10, 'representative', i, 'value', val)
    # step 6: done15 / done17 / done8 (premises grow from {13, 24, 34, 35, 36})
    current = {13, 24, 34, 35, 36}
    for a in (15, 17, 8):
        assert pair_tree(os.path.join(src, f'done{a}.zip'), set(current), a) == a
        current.add(a)
        dead.add(a)
        say('orbit', a, 'excluded')
    # step 7: joint{a}.zip (rows = [bound, weight, members...])
    for a in (11, 19, 16, 29, 32, 25, 18, 12, 1, 4):
        with zipfile.ZipFile(os.path.join(src, f'joint{a}.zip')) as z:
            base, nodes = json.loads(z.read('data.json'))
        base = set(base)
        assert base <= dead and a not in dead and nodes
        i = idx[O[a]]
        live = live_of(i, base)
        done = False
        for u, j, rows in nodes:
            assert u == i and not done and (j == -1 or j in live)
            anchors = (i,) if j == -1 else (i, j)
            active = live if j == -1 else after_of(i, j, live)
            rr = []
            for row in rows:
                assert all(type(x) is int for x in row)
                rr.append((row[0], row[1], row[2:]))
            val = cover(rr, active, anchors, ('joint', a, j))
            values.append(val)
            say('  joint', a, i, j, 'value', val)
            if j == -1:
                done = True
            else:
                live -= images(i, j)
        assert done
        dead.add(a)
        say('orbit', a, 'excluded')
    assert dead == {1, 4, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 24, 25, 29, 32, 34, 35, 36, 37}, sorted(dead)
    excl = [k for k in range(n) if C[k] in dead]
    assert len(excl) == 1258
    return excl, values
