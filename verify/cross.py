"""Certificates linking the 7-flip layer and the 5-flip layer, and the common index conventions.

Global indices: 0..407 are the 408 seven-flip words, 408.. are the 2244 five-flip words.

A cross-layer certificate for a set X of seven-flip words ("anchors") proves a number `cost` with
        (number of five-flip words that can coexist with all of X) * Q  <=  cost,        Q = 10^8.
Hence, under the hypothesis "the five-flip layer has at least g words", every X with cost < g*Q is a forbidden
set of the seven-flip layer, and so are its 68 rotation/reflection images (the symmetries act on both layers).
"""
import os, json, hashlib, itertools, functools, multiprocessing
from words import M, P, FULL, all_words, plus_mask, minus_mask, rot, rev, bit, unlabelable_masks, labelable_reference

Q = 10 ** 8
V = all_words(7)
W5 = all_words(5)
nV = len(V)
n5 = len(W5)
assert nV == 408 and n5 == 2244
L = V + W5
plus = [plus_mask(w) for w in L]
minus = [minus_mask(w) for w in L]
_idx = {w: i for i, w in enumerate(V)}
MAPS = [[_idx[rot(rev(v) if r_ else v, t)] for v in V] for r_ in (False, True) for t in range(P)]


def images(X):
    """The 68 rotation/reflection images of a set of seven-flip words."""
    return {tuple(sorted(p[i] for i in X)) for p in MAPS}


@functools.lru_cache(maxsize=1 << 21)
def unlab(ids):
    """ids: sorted tuple of global indices.  True iff these words cannot occur together."""
    return unlabelable_masks(tuple((plus[i], minus[i]) for i in ids))


def compat(a, b):
    return (plus[a] & minus[b]) != 0


def ints(x):
    return all(type(i) is int for i in x)


def check_reasons(X, reasons):
    """Rows [anchors..., i]: five-flip word i cannot coexist with the listed anchors (a subset of X)."""
    removed = set()
    for row in reasons:
        *anc, i = row
        assert type(i) is int and 0 <= i < n5 and i not in removed
        assert anc and ints(anc) and set(anc) <= set(X) and anc == sorted(set(anc))
        assert unlab(tuple(anc + [nV + i])), ('exclusion does not hold', anc, i)
        removed.add(i)
    return removed


def pure_seed(line):
    """A set of seven-flip words that is unlabelable on its own (unconditional forbidden set)."""
    h = [int(x) for x in line.split()]
    assert len(h) == len(set(h)) and all(0 <= v < nV for v in h)
    assert unlab(tuple(sorted(h))), ('seed is labelable', h)
    return h


def slot_cert(dirpath):
    """Unweighted slot count: after removing the five-flip words excluded by the anchors, the remaining words
    fill `len(buckets)` slots, 12 each, one word per slot; so at most len(buckets) // 12 of them coexist."""
    X = [int(x) for x in open(os.path.join(dirpath, 'witness154.txt')).read().split()]
    assert X == sorted(set(X)) and all(0 <= v < nV for v in X)
    reasons = [[int(x) for x in l.split()] for l in open(os.path.join(dirpath, 'reasons154.txt')).read().splitlines()]
    removed = check_reasons(X, reasons)
    buckets = {}
    for i, w in enumerate(W5):
        if i in removed:
            continue
        cnt = 0
        for t in range(M):
            if bit(w, t) == bit(w, t + 1):
                buckets.setdefault((t, tuple(bit(w, t + 1 + 2 * q) for q in range(9))), []).append(nV + i)
                cnt += 1
        assert cnt == 12
    for g in buckets.values():
        for a, b in itertools.combinations(g, 2):
            assert not compat(a, b) and not compat(b, a)
    cap = len(buckets) // 12
    return X, cap * Q + Q - 1              # "at most cap words", expressed as a cost


def cover_cert(path):
    """Weighted clique cover.  File: [X, [reasons, rows]], rows = [weight, members...] where the members are
    pairwise incompatible five-flip words (at most one of them is present).  Then
        Q * #present <= sum over present v of (coverage(v) + shortfall(v)) <= sum of weights + total shortfall."""
    X, (reasons, rows) = json.loads(open(path).read())
    assert ints(X) and len(X) == len(set(X)) and all(0 <= i < nV for i in X)
    X = sorted(X)
    removed = check_reasons(X, reasons)
    live = set(range(n5)) - removed
    wt = [0] * n5
    cost = 0
    for w, *mem in rows:
        assert type(w) is int and w > 0 and mem and ints(mem) and len(set(mem)) == len(mem) and set(mem) <= live
        for a, b in itertools.combinations(mem, 2):
            assert not compat(nV + a, nV + b) and not compat(nV + b, nV + a), ('compatible words in one row', path)
        for a in mem:
            wt[a] += w
        cost += w
    cost += sum(max(0, Q - wt[i]) for i in live)
    return X, cost


def pair_cert(path):
    """Two anchors i, j.  File: [i, j, -1, R, rows].  R: five-flip words excluded by {i, j}.  Rows as in
    `cover_cert`, except that two members may be compatible provided {i, j, a, b} is unlabelable."""
    i, j, d, R, rows = json.loads(open(path).read())
    assert type(i) is int and type(j) is int and 0 <= i < j < nV and d == -1
    assert ints(R) and R == sorted(set(R)) and all(0 <= x < n5 for x in R)
    for x in R:
        assert unlab((i, j, nV + x)), ('exclusion does not hold', path, x)
    live = set(range(n5)) - set(R)
    wt = [0] * n5
    cost = 0
    for row in rows:
        price, *mem = row
        assert ints(row) and price > 0 and mem and mem == sorted(set(mem)) and set(mem) <= live
        for a, b in itertools.combinations(mem, 2):
            if compat(nV + a, nV + b):
                assert unlab((i, j, nV + a, nV + b)), ('two row members can coexist with the anchors', path, a, b)
        for a in mem:
            wt[a] += price
        cost += price
    cost += sum(max(0, Q - wt[a]) for a in live)
    return [i, j], cost


def _job(job):
    kind, path = job
    X, cost = {'slot': slot_cert, 'cover': cover_cert, 'pair': pair_cert}[kind](path)
    return X, cost


def verify_common(data, pool):
    """Verify the inputs shared by branch A and branch B.
    Returns (set of unconditional forbidden sets, list of (anchors, cost))."""
    S = os.path.join(data, 'cross', 'seven')
    bases = [os.path.join(data, 'cross', x) for x in ('night154', 'night22', 'joint327')]
    pure_files = [os.path.join(S, n) for n in ('learn_7_24.txt', 'extra.txt', 'batch.txt', 'batch2.txt')]
    pure_files += [os.path.join(b, 'extra.txt') for b in bases]
    names = sorted(os.listdir(S))
    jobs = [('slot', S)]
    jobs += [('pair', os.path.join(S, p)) for p in names if p.startswith('pair_') and p.endswith('_-1.json')]
    jobs += [('cover', os.path.join(S, p)) for p in names if p.startswith('mix-') and p.endswith('.json')]
    for b in bases:
        jobs += [('cover', os.path.join(b, 'cuts', p)) for p in sorted(os.listdir(os.path.join(b, 'cuts'))) if p.endswith('.json')]
    pure = set()
    nseed = 0
    for f in pure_files:
        for h in pool.map(pure_seed, open(f, encoding='ascii').read().splitlines(), chunksize=8):
            pure |= images(h)
            nseed += 1
    certs = pool.map(_job, jobs, chunksize=4)
    print(f'  shared inputs: {nseed} unconditional seeds -> {len(pure)} forbidden sets; '
          f'{len(certs)} cross-layer certificates verified', flush=True)
    return pure, certs


def cross_sets(certs, goal5):
    out = set()
    used = 0
    for X, cost in certs:
        if cost < goal5 * Q:
            out |= images(X)
            used += 1
    return out, used


def self_test(trials=3000, seed=1):
    """Cross-check the fast decision procedure against the plain reference implementation."""
    import random
    rnd = random.Random(seed)
    allids = list(range(nV + n5))
    bad = 0
    for _ in range(trials):
        ids = tuple(sorted(rnd.sample(allids, rnd.choice((3, 3, 4, 4, 5, 6)))))
        r = unlab(ids)
        assert r == (not labelable_reference(ids, plus, minus))
        bad += r
    print(f'  decision procedure: fast and reference versions agree on {trials} random families ({bad} unlabelable)', flush=True)
