#!/usr/bin/env python3
"""Re-verify the five statements behind  T(17) <= 323  (every 324 points determine an angle >= 160 degrees):

    five-flip layer >= g   =>   seven-flip layer <= 173 - g          for g = 151, 152, 153, 154, 155.

With the layer caps checked by run_all.py (17, 133, 155, 23) this gives  five + seven <= 173  in every case,
hence at most 17 + 133 + 173 = 323 points.

    python3 verify/run_324.py [--data data324] [--proofs proofs] [--build build] [--jobs N] [--only 151,152]

Needs Python 3.8+ (standard library only) and a C compiler (`cc`).  See README.md for time and memory.

Fix g and put K = 174 - g.  Suppose a width-17 configuration has at least g five-flip words, and let L be its
seven-flip layer with its true directions d.  Suppose |L| >= K.  The script maintains statements that hold for
every such L and derives a contradiction:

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
                  clique of K - 2 words, so k is dropped from R[i][j];
  projection      if for every k in R[i][j] the same search with a third word x fixed finds no K - 3 further
                  words, then {i, j, x} is forbidden; if only some k fail, that is a local fact.

All statements are closed under the 68 rotations and reflections, which is used throughout.  Finally every
clause of the published formula is matched against these statements (or against the generic part, rebuilt
here), and the LRAT proof of unsatisfiability is checked with rup.c.
"""
import argparse, ctypes, functools, hashlib, itertools, json, lzma, multiprocessing, os, random, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import words, cross as J
from run_all import make_pool

nV, n5, Q, P = J.nV, J.n5, J.Q, 34
plus, minus, FULL = J.plus, J.minus, words.FULL
LIMIT = 200_000_000          # node limit of one exact search; exceeding it counts as failure
ARGS = None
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
    # (d) the exact search agrees with brute force on small random graphs with forbidden triples and quadruples
    cand = (ctypes.c_ubyte * nV)()
    adj = (ctypes.c_ubyte * (nV * nV))()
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
        banned = [set(t) for t in tri] + [set(q) - {0} for q in quad]       # word 0 is one of the two fixed words
        best = 0
        for size in range(len(vs), 0, -1):
            for c in itertools.combinations(sorted(vs), size):
                if all(p in edges or (p[1], p[0]) in edges for p in itertools.combinations(c, 2)) and not any(b <= set(c) for b in banned):
                    best = size
                    break
            if best:
                break
        for size in (best, best + 1):
            res = lib.k_no_clique(cand, adj, size, 0, 1, LIMIT)
            need((res > 0) == (size > best), 'exact search disagrees with brute force', trial, size, best)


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
    return lib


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


# ---------------------------------------------------------------- the formula

def audit(lib, T, S, AUX, cnf_path, K):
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
    kinds = {'forbidden set from certificates': 0, 'projected triple': 0, 'pair with empty direction set': 0, 'triple failing filtering': 0}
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
        K = 174 - g
        need(meta['g'] == g and meta['K'] == K and 151 <= g <= 155, 'unexpected branch')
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
        T = Table()
        M = Facts()
        AUX = set()
        for st in meta['stages']:
            d = os.path.join(bdir, st['dir'])
            nd = 0
            for c in readints(os.path.join(d, 'drops.txt')):
                need(len(c) == 3 and c in VD, 'no checked certificate for a claimed drop', c)
                if T.get(c[0], c[1]) >> c[2] & 1:
                    T.drop(*c)
                    nd += 1
            n, nodes, dropped = eliminate(lib, T, small(S, AUX), os.path.join(d, 'plain.txt'), K, M if M.used else None)
            need(T.digest() == st['table_sha256'], 'direction table differs from the recorded one', st['name'])
            msg = f'    stage {st["name"]}: {nd} directions dropped by price, {n} eliminations replayed ({nodes} nodes, {dropped} directions)'
            proj = set()
            if st['project']:
                proj, n, nodes = project(lib, T, small(S, AUX), os.path.join(d, 'project.jsonl'), K, M if M.used else None)
                msg += f'; {n} third-word exclusions -> {len(proj)} triples'
            if st['local']:
                n, nodes = local_facts(lib, T, small(S, AUX), os.path.join(d, 'local.jsonl'), K, M)
                msg += f'; {n} local facts'
            AUX |= proj
            out.append(msg + f'  [{time.time() - t0:.0f} s]')
        cnf_path = os.path.join(ARGS.build, f'324-{g}.cnf')
        blob = lzma.open(os.path.join(bdir, 'input.cnf.xz'), 'rb').read()
        need(hashlib.sha256(blob).hexdigest() == meta['cnf_sha256'], 'formula differs from the recorded one')
        open(cnf_path, 'wb').write(blob)
        nv, nc, nb, kinds = audit(lib, T, S, AUX, cnf_path, K)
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


def main():
    global ARGS
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data324'))
    ap.add_argument('--proofs', default=os.path.join(root, 'proofs'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    ap.add_argument('--only', default='151,152,153,154,155')
    ap.add_argument('--no-proofs', action='store_true', help='re-check the certificates and the formulas only')
    ARGS = ap.parse_args()
    os.makedirs(ARGS.build, exist_ok=True)
    branches = sorted(int(v) for v in ARGS.only.split(','))
    t0 = time.time()
    print('[0] build and self-test', flush=True)
    build_tools()
    self_test(load_kernel())
    print('  direction maps, half turn, C filtering against the complete procedure, exact search against brute force: ok', flush=True)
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
    if all(results.get(g) for g in (151, 152, 153, 154, 155)) and not ARGS.no_proofs:
        print('ALL CHECKS PASSED.')
        print('With five-flip <= 155 and seven-flip <= 23 (run_all.py):  five-flip + seven-flip <= 173 in every case.')
        print('Hence a width-17 configuration has at most 17 + 133 + 173 = 323 points.')
        return 0
    if all(results.get(g) for g in branches):
        print('The requested checks passed (not the complete set: see --only / --no-proofs).')
        return 0
    print('NOT VERIFIED: see messages above.')
    return 1


if __name__ == '__main__':
    sys.exit(main())
