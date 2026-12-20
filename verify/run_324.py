#!/usr/bin/env python3
"""Re-verify a family of statements

    five-flip layer >= g   =>   seven-flip layer <= K - 1          (g + K the same for all members)

from a data directory:

    data324   g = 151, ..., 155,  K = 174 - g:  five + seven <= 173,  hence T(17) <= 323   (the default)
    data323   g = 150, ..., 155,  K = 173 - g:  five + seven <= 172,  hence T(17) <= 322   (see run_323.py)

The layer caps checked by run_all.py (17, 133, 155, 23) cover the smaller values of g.

    python3 verify/run_324.py [--data data324] [--proofs proofs] [--build build] [--jobs N] [--only 151,152]

Needs Python 3.8+ (standard library only) and a C compiler (`cc`).  See README.md for time and memory.

Fix g and K.  Suppose a width-17 configuration has at least g five-flip words, and let L be its seven-flip
layer with its true directions d.  Suppose |L| >= K.  The script maintains statements that hold for every such
L and derives a contradiction:

  forbidden set F        F is not contained in L.
  direction table R      if i, j are in L then d(i, j) is in R[i][j].
  local fact (x; i,j,k)  if x, i, j are in L then d(i, j) != k.

Sources (each re-checked here from the raw certificate, nothing is taken on trust):

  seed            a family of seven-flip words that admits no direction labelling at all;
  cover           anchors X (seven-flip words) and a weighted cover of the five-flip words showing that at most
                  cost / 10^8 five-flip words fit next to X; if cost < g * 10^8 then X is forbidden;
  fixed direction the same with two anchors and d(x, y) pinned; if cost < g * 10^8 the direction is dropped;
  elimination     with d(i, j) = k pinned, the words that can accompany i and j form a graph (three- and
                  four-word short-arc filtering, forbidden sets, local facts); an exact search shows it has no
                  clique of K - 2 words that avoids the forbidden sets of up to 12 words, so k is dropped
                  from R[i][j];
  projection      if for every k in R[i][j] the same search with a third word x fixed finds no K - 3 further
                  words, then {i, j, x} is forbidden; if only some k fail, that is a local fact;
  cross-layer     (data323) with d(i, j) = k pinned, some five-flip words are excluded one by one: the
                  seven-flip words that pass the filtering together with i, j and the five-flip word contain no
                  K - 2 words that can occur together; a weighted cover of the other five-flip words costs
                  < g * 10^8; so k is dropped from R[i][j];
  stage set       (data323) a set X of seven-flip words that fails the filtering under the table and the local
                  facts reached at some stage - or that excludes five-flip words in this way, with a cover of
                  the others of cost < g * 10^8; X is forbidden from then on.

All statements are closed under the 68 rotations and reflections, which is used throughout.  Finally every
clause of the published formula is matched against these statements (or against the generic part, rebuilt
here), and the LRAT proof of unsatisfiability is checked with rup.c.
"""
import argparse, array, ctypes, functools, hashlib, itertools, json, lzma, multiprocessing, os, random, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import words, cross as J
from run_all import make_pool

nV, n5, Q, P = J.nV, J.n5, J.Q, 34
plus, minus, FULL = J.plus, J.minus, words.FULL
LIMIT = 200_000_000          # node limit of one exact search; exceeding it counts as failure
SPLIT_AFTER = 2_000_000      # cross-layer certificates: node limit before the search is split into cases
ARGS = None
FAMILY = {}                  # g -> K, read from the data directory by discover()
POOL = {}                    # results of step [1], inherited by the branch workers


def need(ok, *why):
    if not ok:
        raise AssertionError(why)


def valid(ids, bound, low=1):
    return len(ids) >= low and all(type(i) is int and 0 <= i < bound for i in ids) and len(set(ids)) == len(ids)


def rot17(m):
    return ((m >> 17) | (m << 17)) & FULL


def readints(path):
    return [tuple(map(int, line.split())) for line in open(path, encoding='ascii').read().splitlines() if line.strip()]


# ---------------------------------------------------------------- certificates

@functools.lru_cache(maxsize=1 << 21)
def unlab_pin(ids, pin):
    """Complete decision: True iff the words ids (global indices; the first two are seven-flip words) admit no
    direction labelling with d(ids[0], ids[1]) = pin."""
    n = len(ids)
    D = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a != b:
                t = plus[ids[a]] & minus[ids[b]]
                if a == 0 and b == 1:
                    t &= 1 << pin
                if a == 1 and b == 0:
                    t &= 1 << ((pin + 17) % P)
                if not t:
                    return True
                D[a][b] = t
    return not words._solve(D, n)


def price(removed, rows, exclusive):
    """rows = [weight, five-flip words...]; any two words of a row must be unable to occur together (directly
    incompatible, or exclusive(i, j) holds).  Returns  sum of weights + shortfall of every word not removed."""
    got = {}
    total = 0
    for row in rows:
        w, *grp = row
        need(type(w) is int and w > 0 and valid(grp, n5) and removed.isdisjoint(grp), 'bad row')
        for i, j in itertools.combinations(grp, 2):
            if J.compat(nV + i, nV + j):
                need(exclusive is not None and exclusive(min(i, j), max(i, j)), 'two words of a row can coexist', i, j)
        for i in grp:
            got[i] = got.get(i, 0) + w
        total += w
    for i in range(n5):
        if i not in removed:
            total += max(0, Q - got.get(i, 0))
    return total


def check_seed(x):
    need(valid(x, nV, 2) and J.unlab(tuple(sorted(x))), 'seed is labelable', x)
    return tuple(sorted(x))


def check_cover(line):
    """[kind, X, why, rows].  kind 0: why = rows [anchors..., b] meaning "these anchors exclude five-flip word b";
    kind 1: why = five-flip words excluded by all of X together, and two words of a row may also be exclusive
    only in the presence of X.  Returns (X, cost)."""
    kind, X, why, rows = json.loads(line)
    need(kind in (0, 1) and valid(X, nV, 2), 'bad anchors')
    Xs = tuple(sorted(X))
    if kind == 1:
        need(valid(why, n5, 0), 'bad removal list')
        for t in why:
            need(J.unlab(Xs + (nV + t,)), 'removal not justified', X, t)
        return Xs, price(set(why), rows, lambda i, j: J.unlab(Xs + (nV + i, nV + j)))
    removed = set()
    for row in why:
        *a, b = row
        need(type(b) is int and 0 <= b < n5 and b not in removed and valid(a, nV) and set(Xs).issuperset(a), 'bad removal row', row)
        need(J.unlab(tuple(sorted(a)) + (nV + b,)), 'removal not justified', X, row)
        removed.add(b)
    return Xs, price(removed, rows, None)


def check_price(line):
    """[x, y, d, ban, rows]: everything conditional on d(x, y) = d.  Returns (x, y, d, cost)."""
    x, y, d, ban, rows = json.loads(line)
    need(type(x) is int and type(y) is int and type(d) is int and 0 <= x < y < nV and 0 <= d < P and (plus[x] & minus[y]) >> d & 1, 'bad direction')
    need(valid(ban, n5, 0), 'bad removal list')
    for t in ban:
        need(unlab_pin((x, y, nV + t), d), 'removal not justified', x, y, d, t)
    return x, y, d, price(set(ban), rows, lambda i, j: unlab_pin((x, y, nV + i, nV + j), d))


# ---------------------------------------------------------------- symmetry on (pair, direction)

def dir_images(x, y, d):
    """The 68 images of "d(x, y) = d".  MAPS[t] rotates by t, MAPS[34 + t] reflects and rotates by t; directions
    then move by  d -> d - t  and  d -> 32 - d - t  (checked in self_test)."""
    out = set()
    for pos, m in enumerate(J.MAPS):
        r = pos % P
        dd = (d - r) % P if pos < P else (32 - d - r) % P
        i, j = m[x], m[y]
        out.add((i, j, dd) if i < j else (j, i, (dd + 17) % P))
    return out


def self_test(lib):
    global LIMIT, SPLIT_AFTER
    J.self_test()
    rng = random.Random(324)
    # (a) the direction sets D(u, v) are carried onto each other exactly by the maps used in dir_images
    for pos, m in enumerate(J.MAPS):
        r = pos % P
        for _ in range(4000):
            x, y = rng.sample(range(nV), 2)
            img = 0
            for d in range(P):
                if (plus[x] & minus[y]) >> d & 1:
                    img |= 1 << ((d - r) % P if pos < P else (32 - d - r) % P)
            need(img == plus[m[x]] & minus[m[y]], 'direction map is wrong', pos)
    # (b) the half turn is word i -> 407 - i (used by the lexicographic symmetry break of the formulas)
    need(all(J.MAPS[17][i] == nV - 1 - i for i in range(nV)), 'half turn is not the index reversal')
    # (c) filtering in C never rejects something the complete procedure accepts
    R = Table().R
    ids = (ctypes.c_int * 4)()
    rejected = 0
    for _ in range(30000):
        n = rng.choice((3, 4))
        w = rng.sample(range(nV), n)
        dom = plus[w[0]] & minus[w[1]]
        if not dom:
            continue
        pin = rng.choice([d for d in range(P) if dom >> d & 1])
        for t in range(n):
            ids[t] = w[t]
        if not lib.k_consistent_m(R, None, ids, n, pin):
            rejected += 1
            need(unlab_pin(tuple(w), pin), 'C filtering rejected a labelable family', w, pin)
    need(rejected > 1000, 'self-test too weak')
    #     ... also with a five-flip word added (k_cross)
    F = (ctypes.c_uint64 * nV)()
    cand = (ctypes.c_ubyte * nV)()
    adj = (ctypes.c_ubyte * (nV * nV))()
    rejected = 0
    for _ in range(20000):
        i, j, c, c2 = rng.sample(range(nV), 4)
        x = rng.randrange(n5)
        dom = plus[i] & minus[j]
        if not dom:
            continue
        pin = rng.choice([d for d in range(P) if dom >> d & 1])
        for t in range(nV):
            F[t] = plus[t] & minus[nV + x]
            cand[t] = 1 if t in (c, c2) else 0
        adj[c * nV + c2] = adj[c2 * nV + c] = 1
        lib.k_cross(R, None, F, i, j, pin, cand, adj, 1)
        for t in (c, c2):
            if not cand[t]:
                rejected += 1
                need(unlab_pin((i, j, t, nV + x), pin), 'k_cross rejected a word that can be present', i, j, t, x, pin)
        if cand[c] and cand[c2] and not adj[c * nV + c2]:
            rejected += 1
            need(unlab_pin((i, j, c, c2, nV + x), pin), 'k_cross rejected a pair that can be present', i, j, c, c2, x, pin)
        adj[c * nV + c2] = adj[c2 * nV + c] = 0
    need(rejected > 1000, 'self-test too weak (five-flip word)')
    #     ... and for larger sets (k_consistent_n): never rejects a labelable family, and equals a plain Python
    #     version of the same filtering, also with local facts and with a five-flip word added
    arc = [[sum(1 << c for c in range(P) if words.cdist(a, c) + words.cdist(c, b) == words.cdist(a, b)) for b in range(P)] for a in range(P)]
    Mt = Facts()
    for _ in range(3000):
        c, a, b = rng.sample(range(40), 3)
        lib.k_fact_add(Mt, c, a, b, rng.randrange(P))
    ids = (ctypes.c_int * 24)()
    rejected = both = 0
    for trial in range(6000):
        n = rng.choice((3, 4, 5, 6, 7, 9))
        w = sorted(rng.sample(range(40) if trial % 3 == 0 else range(nV), n))
        x = rng.randrange(n5) if trial % 2 else None
        facts = Mt if trial % 3 == 0 else None
        for t in range(n):
            ids[t] = w[t]
        if x is not None:
            for t in w:
                F[t] = plus[t] & minus[nV + x]
        got = lib.k_consistent_n(R, facts, F if x is not None else None, ids, n)
        glob = w + ([nV + x] if x is not None else [])
        m = len(glob)
        dom = [[0] * m for _ in range(m)]
        for a in range(m):
            for b in range(m):
                if a != b:
                    t = plus[glob[a]] & minus[glob[b]]
                    if facts is not None and a < n and b < n:
                        for c in range(n):
                            if c != a and c != b:
                                t &= ~Mt[(w[c] * nV + w[a]) * nV + w[b]]
                    dom[a][b] = t
        alive = all(dom[a][b] for a in range(m) for b in range(m) if a != b)
        changed = alive
        while changed and alive:
            changed = False
            for a, b, c in itertools.permutations(range(m), 3):
                sup = 0
                for u in range(P):
                    if dom[a][c] >> u & 1:
                        for v in range(P):
                            if dom[c][b] >> v & 1:
                                sup |= arc[u][v]
                nv = dom[a][b] & sup
                if nv != dom[a][b]:
                    dom[a][b] = nv
                    changed = True
                    if not nv:
                        alive = False
        need(bool(got) == alive, 'k_consistent_n differs from the plain version', w, x)
        both += 1
        if not got and facts is None:
            rejected += 1
            if m <= 7:
                need(J.unlab(tuple(glob)), 'k_consistent_n rejected a labelable family', glob)
    need(rejected > 300 and both == 6000, 'self-test too weak (larger sets)')
    # (d) the exact search agrees with brute force on small random graphs with forbidden triples, quadruples and
    #     longer sets (words 0 and 1 play the fixed pair), also after fixing a third word
    for trial in range(300):
        vs = rng.sample(range(2, nV), 14)
        for i in range(nV):
            cand[i] = 0
        ctypes.memset(adj, 0, nV * nV)
        for v in vs:
            cand[v] = 1
        edges = set()
        for a, b in itertools.combinations(vs, 2):
            if rng.random() < 0.7:
                edges.add((a, b)); adj[a * nV + b] = 1; adj[b * nV + a] = 1
        tri = sorted({tuple(sorted(rng.sample(vs, 3))) for _ in range(12)})
        quad = sorted({tuple(sorted(rng.sample(vs, 4))) for _ in range(8)} | {tuple(sorted(rng.sample(vs, 3) + [0])) for _ in range(8)})
        lib.k_load(len(tri), (ctypes.c_int * (3 * len(tri)))(*itertools.chain.from_iterable(tri)),
                   len(quad), (ctypes.c_int * (4 * len(quad)))(*itertools.chain.from_iterable(quad)))
        long = sorted({tuple(sorted(rng.sample(vs, rng.choice((5, 6))))) for _ in range(10)}
                      | {tuple(sorted(rng.sample(vs, rng.choice((3, 4))) + [0, 1])) for _ in range(10)}
                      | {tuple(sorted(rng.sample(vs, 4) + [rng.choice((0, 1))])) for _ in range(6)}) if trial % 3 else []
        need(load_long(lib, long) == len(long), 'long sets not loaded')
        lib.k_use_long(1)
        banned = [set(t) for t in tri] + [set(q) - {0} for q in quad] + [set(q) - {0, 1} for q in long]

        def largest(pool_, fixed):
            for size in range(len(pool_), 0, -1):
                for c in itertools.combinations(sorted(pool_), size):
                    if all(p in edges or (p[1], p[0]) in edges for p in itertools.combinations(c, 2)) and not any(b <= set(c) | fixed for b in banned):
                        return size
            return 0

        best = largest(vs, set())
        for size in (best, best + 1):
            res = lib.k_no_clique(cand, adj, size, 0, 1, LIMIT)
            need((res > 0) == (size > best), 'exact search disagrees with brute force', trial, size, best)
        x = vs[trial % len(vs)]
        nb = [v for v in vs if (x, v) in edges or (v, x) in edges]
        best = -1 if any(b <= {x} for b in banned) else largest(nb, {x})
        for size in (best, best + 1):
            if size >= 1:
                res = lib.k_fix_third(cand, adj, size, 0, 1, x, LIMIT)
                need((res > 0) == (size > best), 'search with a fixed third word disagrees with brute force', trial, x, size, best)
    load_long(lib, [])
    lib.k_use_long(0)
    # (e) words that can really occur together are never excluded: 20 seven-flip words and a five-flip word that
    #     admit a direction labelling (complete procedure).  With a pair of them and one of its possible
    #     directions pinned, the plain search, the search with a third word fixed and the search with the
    #     five-flip word must all fail to exclude (table without any certificate)
    saved = LIMIT, SPLIT_AFTER
    LIMIT, SPLIT_AFTER = 2_000_000, 200_000
    fam = (6, 70, 91, 98, 103, 107, 118, 122, 141, 145, 150, 172, 253, 292, 319, 333, 340, 344, 349, 369)
    need(not J.unlab(fam), 'self-test family is not labelable')
    se = Search(lib, R, set())
    done = 0
    for x in (0, 1):
        need(not J.unlab(fam + (nV + x,)), 'self-test family with a five-flip word is not labelable')
        for c in range(nV):
            F[c] = plus[c] & minus[nV + x]
        for i, j in ((fam[0], fam[1]), (fam[3], fam[11]), (fam[7], fam[19])):
            rest = tuple(c for c in fam if c != i and c != j)
            for k in range(P):
                if (plus[i] & minus[j]) >> k & 1 and not unlab_pin((i, j) + rest + (nV + x,), k):
                    se.graph(R, i, j, k, None)
                    need(lib.k_no_clique(se.cand, se.adj, len(fam) - 2, i, j, LIMIT) <= 0, 'search excluded a family that can occur', i, j, k)
                    need(lib.k_fix_third(se.cand, se.adj, len(fam) - 3, i, j, rest[0], LIMIT) <= 0, 'search excluded a third word that can occur', i, j, k)
                    need(five_flip_excluded(lib, R, None, se, F, i, j, k, len(fam), cand, adj) <= 0, 'search excluded a five-flip word that can occur', i, j, k, x)
                    done += 1
    need(done >= 6, 'self-test too weak (family)')
    LIMIT, SPLIT_AFTER = saved


# ---------------------------------------------------------------- C kernel, table, search

def load_kernel():
    so = os.path.join(ARGS.build, 'dirkern.so')
    lib = ctypes.CDLL(so)
    I, V, LL = ctypes.c_int, ctypes.c_void_p, ctypes.c_longlong
    lib.k_init.restype = None
    lib.k_init()
    lib.k_consistent_m.argtypes = [V, V, V, I, I]; lib.k_consistent_m.restype = I
    lib.k_graph_m.argtypes = [V, V, I, I, I, V, V]; lib.k_graph_m.restype = None
    lib.k_load.argtypes = [I, V, I, V]; lib.k_load.restype = None
    lib.k_no_clique.argtypes = [V, V, I, I, I, LL]; lib.k_no_clique.restype = LL
    lib.k_fix_third.argtypes = [V, V, I, I, I, I, LL]; lib.k_fix_third.restype = LL
    lib.k_triples.argtypes = [V, V, I]; lib.k_triples.restype = I
    lib.k_fact_add.argtypes = [V, I, I, I, I]; lib.k_fact_add.restype = None
    lib.k_long.argtypes = [I, V]; lib.k_long.restype = I
    lib.k_use_long.argtypes = [I]; lib.k_use_long.restype = None
    lib.k_cross.argtypes = [V, V, V, I, I, I, V, V, I]; lib.k_cross.restype = None
    lib.k_consistent_n.argtypes = [V, V, V, V, I]; lib.k_consistent_n.restype = I
    return lib


def load_long(lib, sets):
    """Give the kernel the forbidden sets of 5 to 12 words (consulted by the searches after k_use_long(1))."""
    rows = array.array('i')
    n = 0
    for s in sets:
        if 5 <= len(s) <= 12:
            rows.extend(s)
            rows.extend([-1] * (12 - len(s)))
            n += 1
    buf = (ctypes.c_int * (12 * n + 1)).from_buffer_copy(rows.tobytes() + b'\0\0\0\0')
    need(lib.k_long(n, buf) == n, 'bad long forbidden set')
    return n


class Table:
    """Direction table R: 408 x 408 masks of 34 bits; R[j][i] is R[i][j] rotated by 17."""

    def __init__(self):
        self.R = (ctypes.c_uint64 * (nV * nV))()
        for i in range(nV):
            for j in range(nV):
                if i != j:
                    self.R[i * nV + j] = plus[i] & minus[j]

    def get(self, i, j):
        return self.R[i * nV + j]

    def drop(self, i, j, k):
        v = self.R[i * nV + j]
        need(v >> k & 1, 'direction to drop is not in the table', i, j, k)
        v ^= 1 << k
        self.R[i * nV + j] = v
        self.R[j * nV + i] = rot17(v)
        return v == 0

    def kill(self, i, j):
        self.R[i * nV + j] = 0
        self.R[j * nV + i] = 0

    def digest(self):
        return hashlib.sha256(bytes(self.R)).hexdigest()


class Facts(ctypes.c_uint64 * (nV ** 3)):
    used = False


class Search:
    """Loads the forbidden sets of size <= 4 (plus the triples that fail filtering under R) into the kernel and
    builds candidate graphs for a pinned pair."""

    def __init__(self, lib, R, sets):
        self.lib = lib
        cap = 6_000_000
        buf = (ctypes.c_int * (3 * cap))()
        nt = lib.k_triples(R, buf, cap)
        need(nt <= cap, 'triple buffer too small')
        tri = sorted({tuple(buf[3 * t:3 * t + 3]) for t in range(nt)} | {s for s in sets if len(s) == 3})
        quad = [s for s in sets if len(s) == 4]
        lib.k_load(len(tri), (ctypes.c_int * (3 * len(tri) + 1))(*itertools.chain.from_iterable(tri)),
                   len(quad), (ctypes.c_int * (4 * len(quad) + 1))(*itertools.chain.from_iterable(quad)))
        self.tri_of, self.pair_tri, self.quad_of = {}, {}, {}
        for a, b, c in tri:
            for u, vw in ((a, (b, c)), (b, (a, c)), (c, (a, b))):
                self.tri_of.setdefault(u, []).append(vw)
            for uv, w in (((a, b), c), ((a, c), b), ((b, c), a)):
                self.pair_tri.setdefault(uv, []).append(w)
        for q in quad:
            for u, v in itertools.combinations(q, 2):
                self.quad_of.setdefault((u, v), []).append(tuple(w for w in q if w != u and w != v))
        self.cand = (ctypes.c_ubyte * nV)()
        self.adj = (ctypes.c_ubyte * (nV * nV))()

    def graph(self, R, i, j, k, M):
        cand, adj = self.cand, self.adj
        self.lib.k_graph_m(R, M, i, j, k, cand, adj)
        for x in self.pair_tri.get((i, j), ()):
            cand[x] = 0
        for u in (i, j):
            for x, y in self.tri_of.get(u, ()):
                adj[x * nV + y] = 0
                adj[y * nV + x] = 0
        for x, y in self.quad_of.get((i, j), ()):
            adj[x * nV + y] = 0
            adj[y * nV + x] = 0


def small(*families):
    return {s for fam in families for s in fam if len(s) <= 4}


def eliminate(lib, T, sets, path, K, M):
    """Replay the direction eliminations of one stage; T is updated in place."""
    for s in sets:
        if len(s) == 2:
            T.kill(*s)
    se = Search(lib, T.R, sets)
    n = nodes = dropped = 0
    for i, j, k in readints(path):
        need(0 <= i < j < nV and 0 <= k < P and T.get(i, j) >> k & 1, 'bad record', i, j, k)
        se.graph(T.R, i, j, k, M)
        r = lib.k_no_clique(se.cand, se.adj, K - 2, i, j, LIMIT)
        need(r > 0, 'direction cannot be eliminated', path, i, j, k, r)
        nodes += r
        n += 1
        for x, y, d in dir_images(i, j, k):
            T.drop(x, y, d)
            dropped += 1
    return n, nodes, dropped


def project(lib, T, sets, path, K, M):
    se = Search(lib, T.R, sets)
    out = set()
    n = nodes = 0
    for line in open(path, encoding='ascii').read().splitlines():
        i, j, xs = json.loads(line)
        need(type(i) is int and type(j) is int and 0 <= i < j < nV and T.get(i, j) and valid(xs, nV, 0) and i not in xs and j not in xs, 'bad projection record', i, j)
        m = T.get(i, j)
        for k in range(P):
            if m >> k & 1:
                se.graph(T.R, i, j, k, M)
                for x in xs:
                    r = lib.k_fix_third(se.cand, se.adj, K - 3, i, j, x, LIMIT)
                    need(r > 0, 'third word cannot be excluded', path, i, j, k, x, r)
                    nodes += r
                    n += 1
        for x in xs:
            out |= J.images((i, j, x))
    return out, n, nodes


def local_facts(lib, T, sets, path, K, M):
    """Check the local facts of one stage (using only facts established earlier), then add them and their
    images to M."""
    se = Search(lib, T.R, sets)
    groups = {}
    for line in open(path, encoding='ascii').read().splitlines():
        i, j, k, xs = json.loads(line)
        need(type(i) is int and type(j) is int and type(k) is int and 0 <= i < j < nV and 0 <= k < P and T.get(i, j) >> k & 1
             and valid(xs, nV, 0) and i not in xs and j not in xs, 'bad local record', i, j, k)
        groups.setdefault((i, j, k), set()).update(xs)
    new = []
    nodes = 0
    use = M if M.used else None
    for (i, j, k), xs in groups.items():
        se.graph(T.R, i, j, k, use)
        for x in sorted(xs):
            r = lib.k_fix_third(se.cand, se.adj, K - 3, i, j, x, LIMIT)
            need(r > 0, 'local fact does not hold', path, i, j, k, x, r)
            nodes += r
            new.append((x, i, j, k))
    for x, i, j, k in new:
        for pos, mp in enumerate(J.MAPS):
            r = pos % P
            lib.k_fact_add(M, mp[x], mp[i], mp[j], (k - r) % P if pos < P else (32 - k - r) % P)
    M.used = True
    return len(new), nodes


def five_flip_excluded(lib, R, M, se, F, i, j, k, K, cand, adj):
    """With d(i, j) = k pinned and the candidate graph of (i, j, k) in se: can the five-flip word described by F
    (F[c] = its direction set as seen from the seven-flip word c) be present?  It cannot if the seven-flip words
    that pass the short-arc filtering together with i, j and the five-flip word contain no K - 2 words that can
    occur together.  Three attempts: thin the candidates; also thin the edges; do the latter separately for every
    possible pair of directions from i and from j to the five-flip word.  Returns the number of search nodes
    (> 0) if the word is excluded, and a value <= 0 otherwise."""
    ctypes.memmove(cand, se.cand, nV)
    lib.k_cross(R, M, F, i, j, k, cand, se.adj, 0)
    r = lib.k_no_clique(cand, se.adj, K - 2, i, j, 200_000)
    if r > 0:
        return r
    ctypes.memmove(adj, se.adj, nV * nV)
    lib.k_cross(R, M, F, i, j, k, cand, adj, 1)
    r = lib.k_no_clique(cand, adj, K - 2, i, j, SPLIT_AFTER)
    if r > 0:
        return r
    fi, fj, total = F[i], F[j], 0
    for a, b in itertools.product(range(P), repeat=2):
        if fi >> a & 1 and fj >> b & 1:
            F[i], F[j] = 1 << a, 1 << b
            ctypes.memmove(cand, se.cand, nV)
            ctypes.memmove(adj, se.adj, nV * nV)
            lib.k_cross(R, M, F, i, j, k, cand, adj, 1)
            q = lib.k_no_clique(cand, adj, K - 2, i, j, LIMIT)
            if q <= 0:
                total = min(q, -1)
                break
            total += q
    F[i], F[j] = fi, fj
    return total


def cross_covers(lib, T, sets, path, K, M, g):
    """Cross-layer certificates [i, j, k, xs, rows], everything conditional on d(i, j) = k:
    (1) no five-flip word x of xs can be present (five_flip_excluded);
    (2) the rows are a weighted cover of the other five-flip words of cost < g * 10^8, so fewer than g five-flip
        words fit.  Hence d(i, j) != k.  Returns the dropped directions with all their images."""
    se = Search(lib, T.R, sets)
    out = set()
    n = nodes = 0
    F = (ctypes.c_uint64 * nV)()
    cand = (ctypes.c_ubyte * nV)()
    adj = (ctypes.c_ubyte * (nV * nV))()
    for line in open(path, encoding='ascii'):
        i, j, k, xs, rows = json.loads(line)
        need(type(i) is int and type(j) is int and type(k) is int and 0 <= i < j < nV and 0 <= k < P and T.get(i, j) >> k & 1
             and valid(xs, n5, 0), 'bad cross-layer certificate', i, j, k)
        cost = price(set(xs), rows, lambda a, b: unlab_pin((i, j, nV + a, nV + b), k))
        need(cost < g * Q, 'cross-layer certificate too expensive', i, j, k, cost)
        se.graph(T.R, i, j, k, M)
        for x in xs:
            for c in range(nV):
                F[c] = plus[c] & minus[nV + x]
            r = five_flip_excluded(lib, T.R, M, se, F, i, j, k, K, cand, adj)
            need(r > 0, 'five-flip word cannot be excluded', path, i, j, k, x, r)
            nodes += r
            n += 1
        out |= dir_images(i, j, k)
    return out, n, nodes


def stage_sets(lib, T, path, K, M, g):
    """Sets of seven-flip words excluded at this point of the chain.  [X]: X fails short-arc filtering under the
    current direction table and local facts.  [X, ban, rows]: every five-flip word of ban fails the same
    filtering together with X, and the rows are a weighted cover of the other five-flip words (rows of pairwise
    incompatible words) of cost < g * 10^8, so fewer than g five-flip words fit next to X.  Either way X is not
    contained in the seven-flip layer.  Returns the sets with all their images."""
    out = set()
    n = 0
    ids = (ctypes.c_int * 24)()
    F = (ctypes.c_uint64 * nV)()
    for line in open(path, encoding='ascii'):
        rec = json.loads(line)
        X = rec[0]
        need(len(rec) in (1, 3) and valid(X, nV, 2) and len(X) <= min(K, 24), 'bad stage set', X)
        X = sorted(X)
        for t, v in enumerate(X):
            ids[t] = v
        if len(rec) == 1:
            need(not lib.k_consistent_n(T.R, M, None, ids, len(X)), 'set survives filtering', path, X)
        else:
            ban, rows = rec[1], rec[2]
            need(valid(ban, n5, 0), 'bad removal list')
            for b in ban:
                for c in X:
                    F[c] = plus[c] & minus[nV + b]
                need(not lib.k_consistent_n(T.R, M, F, ids, len(X)), 'removal not justified', path, X, b)
            cost = price(set(ban), rows, None)
            need(cost < g * Q, 'stage cover too expensive', path, X, cost)
        out |= J.images(tuple(X))
        n += 1
    return out, n


# ---------------------------------------------------------------- the formula

def audit(lib, T, S, AUX, CORE, cnf_path, K):
    """Every clause of the formula is (a) part of the generic encoding "at least K seven-flip words, slot by
    slot", rebuilt here, (b) part of the half-turn symmetry break, or (c) the negation of a set of words that
    is forbidden by something established above."""
    cnf = open(cnf_path, 'rb').read().splitlines()
    head = cnf[0].split()
    nv, nc = int(head[2]), int(head[3])
    need(nc + 1 == len(cnf), 'clause count differs from the header')
    base_path = cnf_path + '.base'
    words.build(7, K, '-', base_path, quiet=True)
    base = open(base_path, 'rb').read().splitlines()
    os.remove(base_path)
    bv, nb = int(base[0].split()[2]), len(base) - 1
    need(cnf[1:1 + nb] == base[1:], 'generic part differs from the one rebuilt here')
    lex, pre, var = [], [], bv
    for t in range(1, 205):                       # word t-1 against its half-turn image 408-t, lexicographically
        left, right = t, 409 - t
        lex.append(pre + [left, -right])
        if t < 204:
            var += 1
            lex.append(pre + [left, right, var])
            lex.append(pre + [-left, -right, var])
            pre = [-var]
    lexb = [(' '.join(map(str, c)) + ' 0').encode() for c in lex]
    need(var == nv, 'variable count differs')
    p = cnf.index(lexb[0], 1 + nb)
    need(cnf[p:p + len(lexb)] == lexb, 'symmetry-breaking part differs')
    kinds = {'forbidden set from certificates': 0, 'projected triple': 0, 'set excluded at a stage': 0, 'pair with empty direction set': 0, 'triple failing filtering': 0}
    ids = (ctypes.c_int * 3)()
    for row in cnf[1 + nb:p] + cnf[p + len(lexb):]:
        w = list(map(int, row.split()))
        need(w.pop() == 0 and w and all(v < 0 for v in w), 'unexpected clause', row)
        z = tuple(sorted(-v - 1 for v in w))
        need(len(set(z)) == len(z) and len(z) >= 2 and z[-1] < nV, 'unexpected clause', row)
        if z in S:
            kinds['forbidden set from certificates'] += 1
        elif z in AUX:
            kinds['projected triple'] += 1
        elif z in CORE:
            kinds['set excluded at a stage'] += 1
        elif len(z) == 2 and T.get(*z) == 0:
            kinds['pair with empty direction set'] += 1
        elif len(z) == 3:
            ids[0], ids[1], ids[2] = z
            need(not lib.k_consistent_m(T.R, None, ids, 3, -1), 'clause without justification', z)
            kinds['triple failing filtering'] += 1
        else:
            need(False, 'clause without justification', z)
    return nv, nc, nb, kinds


# ---------------------------------------------------------------- one branch

def run_branch(g):
    t0 = time.time()
    out = []
    try:
        bdir = os.path.join(ARGS.data, f'b{g}')
        meta = json.loads(open(os.path.join(bdir, 'chain.json'), encoding='ascii').read())
        K = FAMILY[g]
        need(meta['g'] == g and meta['K'] == K, 'unexpected branch')
        S = set()
        for x in POOL['seeds']:
            if len(x) <= K:
                S |= J.images(x)
        used = 0
        for X, cost in POOL['covers']:
            if cost < g * Q and len(X) <= K:
                S |= J.images(X)
                used += 1
        VD = set()
        usedp = 0
        for x, y, d, cost in POOL['prices']:
            if cost < g * Q:
                VD |= dir_images(x, y, d)
                usedp += 1
        out.append(f'  g = {g}: {used} covers and {usedp} fixed-direction certificates cost less than {g} * 10^8; '
                   f'{len(S)} forbidden sets, {len(VD)} droppable directions')
        lib = load_kernel()
        long_sets = [x for x in S if 5 <= len(x) <= 12]
        nlong = load_long(lib, long_sets)
        out.append(f'    {nlong} of the forbidden sets have 5 to 12 words (used inside the searches of the stages marked "wide")')
        T = Table()
        M = Facts()
        AUX = set()
        CORE = set()                          # sets excluded at some stage (stage_sets)
        pending = set()                       # directions excluded by the cross-layer certificates of the previous stage
        for st in meta['stages']:
            d = os.path.join(bdir, st['dir'])
            nd = 0
            for c in sorted(pending):
                if T.get(c[0], c[1]) >> c[2] & 1:
                    T.drop(*c)
                    nd += 1
            pending = set()
            for c in readints(os.path.join(d, 'drops.txt')):
                need(len(c) == 3 and c in VD, 'no checked certificate for a claimed drop', c)
                if T.get(c[0], c[1]) >> c[2] & 1:
                    T.drop(*c)
                    nd += 1
            lib.k_use_long(1 if st.get('wide') else 0)
            n, nodes, dropped = eliminate(lib, T, small(S, AUX, CORE), os.path.join(d, 'plain.txt'), K, M if M.used else None)
            lib.k_use_long(0)
            need(T.digest() == st['table_sha256'], 'direction table differs from the recorded one', st['name'])
            msg = f'    stage {st["name"]}: {nd} directions dropped by price, {n} eliminations replayed ({nodes} nodes, {dropped} directions)'
            proj = set()
            if st['project']:
                proj, n, nodes = project(lib, T, small(S, AUX, CORE), os.path.join(d, 'project.jsonl'), K, M if M.used else None)
                msg += f'; {n} third-word exclusions -> {len(proj)} triples'
            if st['local']:
                n, nodes = local_facts(lib, T, small(S, AUX, CORE), os.path.join(d, 'local.jsonl'), K, M)
                msg += f'; {n} local facts'
            if st.get('high'):                                   # the same two steps with the long forbidden sets
                lib.k_use_long(1)
                more, n, nodes = project(lib, T, small(S, AUX, CORE), os.path.join(d, 'high.jsonl'), K, M if M.used else None)
                proj |= more
                msg += f'; with long sets: {n} third-word exclusions -> {len(more)} triples'
                n, nodes = local_facts(lib, T, small(S, AUX, CORE), os.path.join(d, 'hlocal.jsonl'), K, M)
                msg += f', {n} local facts'
                lib.k_use_long(0)
            if st.get('sets'):
                more, n = stage_sets(lib, T, os.path.join(d, 'sets.jsonl'), K, M if M.used else None, g)
                CORE |= more
                load_long(lib, long_sets + [x for x in CORE if 5 <= len(x) <= 12])
                msg += f'; {n} sets excluded by filtering at this stage -> {len(more)} forbidden sets'
            if st.get('cross'):
                lib.k_use_long(1)
                pending, n, nodes = cross_covers(lib, T, small(S, AUX, CORE), os.path.join(d, 'cross.jsonl'), K, M if M.used else None, g)
                lib.k_use_long(0)
                msg += f'; {n} five-flip words excluded by cross-layer certificates -> {len(pending)} directions for the next stage'
            AUX |= proj
            out.append(msg + f'  [{time.time() - t0:.0f} s]')
        cnf_path = os.path.join(ARGS.build, f'{150 + g + K}-{g}.cnf')
        blob = lzma.open(os.path.join(bdir, 'input.cnf.xz'), 'rb').read()
        need(hashlib.sha256(blob).hexdigest() == meta['cnf_sha256'], 'formula differs from the recorded one')
        open(cnf_path, 'wb').write(blob)
        nv, nc, nb, kinds = audit(lib, T, S, AUX, CORE, cnf_path, K)
        out.append(f'    formula: {nv} variables, {nc} clauses, sha256 {meta["cnf_sha256"]}')
        out.append(f'    every clause accounted for: generic part {nb}, symmetry break 610, ' + ', '.join(f'{k} {v}' for k, v in kinds.items()))
        ok = True
        if not ARGS.no_proofs:
            proof = os.path.join(ARGS.proofs, meta['proof'])
            if not os.path.exists(proof):
                out.append('    proof file not found')
                ok = False
            else:
                p = subprocess.Popen([os.path.join(ARGS.build, 'rup'), cnf_path], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
                with lzma.open(proof, 'rb') as src:
                    while True:
                        block = src.read(1 << 20)
                        if not block:
                            break
                        p.stdin.write(block)
                p.stdin.close()
                res = p.stdout.read().decode().strip()
                ok = p.wait() == 0 and res.startswith('VERIFIED')
                out.append('    ' + res)
        out.append(f'  g = {g}: five-flip layer >= {g}  =>  seven-flip layer <= {K - 1}   ' + ('CHECKED' if ok else 'NOT CHECKED') + f'  [{time.time() - t0:.0f} s]')
        return g, ok, '\n'.join(out)
    except Exception as e:                  # a failed check, or data that cannot even be read
        out.append(f'  g = {g}: FAILED: {type(e).__name__}: {e}')
        return g, False, '\n'.join(out)


def load_pool(jobs):
    pool = make_pool(jobs)
    pd = os.path.join(ARGS.data, 'pool')
    POOL['seeds'] = list(pool.imap(check_seed, readints(os.path.join(pd, 'seeds.txt')), chunksize=64))
    print(f'  {len(POOL["seeds"])} seeds: no direction labelling exists', flush=True)
    with open(os.path.join(pd, 'covers.jsonl'), encoding='ascii') as f:
        POOL['covers'] = list(pool.imap(check_cover, f, chunksize=4))
    print(f'  {len(POOL["covers"])} covers re-computed; costs from {min(c for _, c in POOL["covers"])} to {max(c for _, c in POOL["covers"])}', flush=True)
    with open(os.path.join(pd, 'prices.jsonl'), encoding='ascii') as f:
        POOL['prices'] = list(pool.imap(check_price, f, chunksize=4))
    print(f'  {len(POOL["prices"])} fixed-direction certificates re-computed; costs from {min(c[3] for c in POOL["prices"])} to {max(c[3] for c in POOL["prices"])}', flush=True)
    pool.close()
    pool.join()


def build_tools():
    subprocess.run(['cc', '-std=gnu11', '-O2', '-shared', '-fPIC', '-o', os.path.join(ARGS.build, 'dirkern.so'), os.path.join(HERE, 'dirkern.c')], check=True)
    subprocess.run(['cc', '-std=gnu11', '-O2', '-o', os.path.join(ARGS.build, 'rup'), os.path.join(HERE, 'rup.c')], check=True)


def discover(data):
    """The statements claimed by the data directory: {g: K} for 'five-flip >= g  =>  seven-flip <= K - 1'."""
    family = {}
    for name in sorted(os.listdir(data)):
        if name.startswith('b') and name[1:].isdigit():
            meta = json.loads(open(os.path.join(data, name, 'chain.json'), encoding='ascii').read())
            need(meta['g'] == int(name[1:]) and type(meta['K']) is int, 'bad chain.json in ' + name)
            family[meta['g']] = meta['K']
    need(family, 'no branches in the data directory')
    total = {g + K for g, K in family.items()}
    g0 = min(family)
    need(len(total) == 1, 'the branches do not belong to one family')
    need(all(4 <= K <= 24 for K in family.values()) and max(family) <= 155, 'unexpected branch')
    complete = sorted(family) == list(range(g0, 156))        # g = g0, ..., 155 without gaps
    return family, total.pop(), g0, complete


def main():
    global ARGS, FAMILY
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data324'))
    ap.add_argument('--proofs', default=os.path.join(root, 'proofs'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    ap.add_argument('--only', default='', help='comma-separated values of g (default: every branch in the data directory)')
    ap.add_argument('--no-proofs', action='store_true', help='re-check the certificates and the formulas only')
    ARGS = ap.parse_args()
    os.makedirs(ARGS.build, exist_ok=True)
    FAMILY, total, g0, complete = discover(ARGS.data)
    branches = sorted(int(v) for v in ARGS.only.split(',')) if ARGS.only else sorted(FAMILY)
    need(all(g in FAMILY for g in branches), 'no such branch in the data directory')
    cap = max(total - 1, g0 - 1 + 23)       # g0 - 1 five-flip words or fewer: use the cap 23 on the seven-flip layer
    t0 = time.time()
    print('[0] build and self-test', flush=True)
    build_tools()
    self_test(load_kernel())
    print('  direction maps, half turn, C filtering against the complete procedure, exact search against brute force,\n'
          '  a family that can occur is not excluded: ok', flush=True)
    print('[1] pool of certificates (each checked once; the cost decides which branches may use it)', flush=True)
    load_pool(ARGS.jobs)
    print(f'  [{time.time() - t0:.0f} s]', flush=True)
    print('[2] branches', flush=True)
    pool = make_pool(min(ARGS.jobs, len(branches)))          # forked now, so the workers inherit POOL
    results = {}
    for g, ok, text in pool.imap(run_branch, branches):
        results[g] = ok
        print(text, flush=True)
    pool.close()
    pool.join()
    print()
    if complete and all(results.get(g) for g in FAMILY) and not ARGS.no_proofs:
        print('ALL CHECKS PASSED.')
        print(f'Checked:  five-flip layer >= g  =>  seven-flip layer <= {total - 1} - g   for g = {g0}, ..., 155.')
        print(f'With five-flip <= 155 and seven-flip <= 23 (run_all.py):  five-flip + seven-flip <= {cap} in every case.')
        print(f'Hence a width-17 configuration has at most 17 + 133 + {cap} = {150 + cap} points.')
        return 0
    if all(results.get(g) for g in branches):
        print('The requested checks passed (not the complete set: see --only / --no-proofs, or branches are missing).')
        return 0
    print('NOT VERIFIED: see messages above.')
    return 1


if __name__ == '__main__':
    sys.exit(main())
