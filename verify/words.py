"""Word model for width M = 17 and the base SAT encoding of one layer.

Model (necessary conditions for a `TBConfig N 17`, see README section "From TBConfig to words"):
  * every point is a 0/1 word w on Z_34 with w(t+17) = 1 - w(t) and no isolated letter
    (never two flips in a row); the number f of flips in a half period is odd, f in {1,3,5,7};
  * D(u,v) = { t : u(t) = u(t+1) = 1 and v(t) = v(t+1) = 0 };
  * a family of words is "labelable" if one can choose d(u,v) in D(u,v) with d(v,u) = d(u,v) + 17 such that
    for all distinct x, z, y the value d(x,y) lies on the closed short arc between d(x,z) and d(z,y)
    (no restriction when these two are antipodal).
A set of words that is not labelable cannot occur together in a configuration.

Words are stored as 34-bit integers, bit t = w(t).  Standard library only.
"""
import sys, hashlib, itertools, functools

M = 17
P = 34
FULL = (1 << P) - 1


def bit(w, t):
    return (w >> (t % P)) & 1


def all_words(f):
    """All words with exactly f flips per half period, in increasing order of their low 17 bits."""
    out = []
    for a in range(1 << M):
        w = a | ((~a & ((1 << M) - 1)) << M)                       # w(t+17) = 1 - w(t)
        ch = [bit(w, t) != bit(w, t + 1) for t in range(M)]
        if sum(ch) == f and not any(ch[t] and ch[t - 1] for t in range(M)):
            out.append(w)
    return out


def plus_mask(w):
    return sum(1 << t for t in range(P) if bit(w, t) == 1 and bit(w, t + 1) == 1)


def minus_mask(w):
    return sum(1 << t for t in range(P) if bit(w, t) == 0 and bit(w, t + 1) == 0)


def rot(w, r):
    """Rotated word w'(t) = w(t + r)."""
    return ((w >> r) | (w << (P - r))) & FULL


def rev(w):
    """Reflected word w'(t) = w(33 - t)."""
    return int(format(w, '034b')[::-1], 2)


def cdist(a, b):
    d = abs(a - b) % P
    return min(d, P - d)


def on_arc(c, a, b):
    """c on the closed short arc between a and b (the whole circle when a, b are antipodal)."""
    return cdist(a, c) + cdist(c, b) == cdist(a, b)


ARC = [[sum(1 << c for c in range(P) if on_arc(c, a, b)) for b in range(P)] for a in range(P)]


def rot17(m):
    """Add 17 to every element of a set of residues given as a 34-bit mask."""
    return ((m >> M) | (m << M)) & FULL


def labelable_reference(core, plus, minus):
    """Complete decision procedure, plain version (kept as a reference for cross-checking `unlabelable`).
    Candidate sets are bit masks.  Repeatedly delete candidates violating the short-arc law for some triple
    (empty set = impossible); when nothing changes, branch on the pair with the fewest candidates."""
    n = len(core)
    D0 = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                D0[i][j] = plus[core[i]] & minus[core[j]]
    for i in range(n):
        for j in range(i + 1, n):
            assert D0[j][i] == rot17(D0[i][j])
            if not D0[i][j]:
                return False

    def propagate(D):
        changed = True
        while changed:
            changed = False
            for x in range(n):
                for y in range(n):
                    if x == y:
                        continue
                    for z in range(n):
                        if z == x or z == y:
                            continue
                        reach = 0
                        a_ = D[x][z]
                        b_ = D[z][y]
                        ta = 0
                        while a_:
                            if a_ & 1:
                                tb_ = 0
                                bb = b_
                                while bb:
                                    if bb & 1:
                                        reach |= ARC[ta][tb_]
                                    bb >>= 1
                                    tb_ += 1
                            a_ >>= 1
                            ta += 1
                        nv = D[x][y] & reach
                        if nv != D[x][y]:
                            if not nv:
                                return False
                            D[x][y] = nv
                            D[y][x] = rot17(nv)
                            changed = True
        return True

    def solve(D):
        if not propagate(D):
            return False
        best = None
        for i in range(n):
            for j in range(i + 1, n):
                c = bin(D[i][j]).count('1')
                if c > 1 and (best is None or c < best[0]):
                    best = (c, i, j)
        if best is None:
            return True                     # all singletons and stable under propagation: a valid labelling
        _, i, j = best
        for t in range(P):
            if D[i][j] >> t & 1:
                E = [row[:] for row in D]
                E[i][j] = 1 << t
                E[j][i] = rot17(1 << t)
                if solve(E):
                    return True
        return False

    return solve([row[:] for row in D0])


@functools.lru_cache(maxsize=1 << 21)
def span(a, b):
    """Union of the short arcs Arc(x, y) over x in a, y in b (masks)."""
    r = 0
    B = [t for t in range(P) if b >> t & 1]
    for x in range(P):
        if a >> x & 1:
            row = ARC[x]
            for y in B:
                r |= row[y]
    return r


def _propagate(D, n):
    changed = True
    while changed:
        changed = False
        for z in range(n):
            for x in range(n):
                if x == z:
                    continue
                for y in range(x + 1, n):       # the constraint for (y, x) is the antipodal image of (x, y)
                    if y == z:
                        continue
                    nv = D[x][y] & span(D[x][z], D[z][y])
                    if nv != D[x][y]:
                        if not nv:
                            return False
                        D[x][y] = nv
                        D[y][x] = rot17(nv)
                        changed = True
    return True


def _solve(D, n):
    if not _propagate(D, n):
        return False
    best = None
    for i in range(n):
        for j in range(i + 1, n):
            c = bin(D[i][j]).count('1')
            if c > 1 and (best is None or c < best[0]):
                best = (c, i, j)
    if best is None:
        return True
    _, i, j = best
    for t in range(P):
        if D[i][j] >> t & 1:
            E = [row[:] for row in D]
            E[i][j] = 1 << t
            E[j][i] = rot17(1 << t)
            if _solve(E, n):
                return True
    return False


def unlabelable_masks(pm):
    """pm: tuple of (plus_mask, minus_mask) pairs.  True iff the words cannot occur together.
    Same mathematics as `labelable_reference` (complete search), with memoised arc unions."""
    n = len(pm)
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                D[i][j] = pm[i][0] & pm[j][1]
                if not D[i][j]:
                    return True
    return not _solve(D, n)


# Slot-weight tables for the 3-flip and 5-flip layers (certificate data; the properties needed for soundness,
# equal load per word, equal number of slots per cut, words in one slot pairwise incompatible, are asserted below).
SCHEMES = {
    (5, 156): (3, dict.fromkeys((33410, 10402, 10370, 8354, 8706, 8226, 40994, 41474, 43170, 2594, 2210, 2178, 35490, 546), 1)),
    (3, 134): (7, {10754: 1, 2690: 1, 2562: 2, 2050: 2, 10242: 2, 2722: 1, 43010: 1, 674: 2, 642: 2, 514: 2, 8194: 1,
                   10914: 1, 40962: 1, 162: 3, 130: 2, 43682: 1, 34: 3}),
}


def build(f, k, seedfile, out, quiet=False):
    """CNF saying: "k words of the f-flip layer can be chosen".  Variables 1..n = words.
    Clauses, in this order:
      1. (-i, -j) for every incompatible pair (D(i,j) empty);
      2. slots: for each cut t (0..16) and each word not flipping at t, the word occupies `mult` slots
         (t, signature, replica); words in one slot are pairwise incompatible, so a slot holds at most one
         chosen word.  Every word occupies the same number `degree` of slots, so choosing k words leaves at most
         budget = #slots - k*degree empty slots ("holes").  By the cycle lemma the configuration can be rotated
         so that the number of holes in cuts 0..t is at most floor(budget*(t+1)/17) for every t; a sequential
         counter enforces these prefix bounds;
      3. for every seed (a set of words verified here to be unlabelable) all 68 rotation/reflection images.
    """
    W = all_words(f)
    n = len(W)
    idx = {w: i for i, w in enumerate(W)}
    plus = [plus_mask(w) for w in W]
    minus = [minus_mask(w) for w in W]
    degree, weight = SCHEMES.get((f, k), (M - f, None))
    clauses = []
    buckets = {}
    for i, w in enumerate(W):
        for j in range(i):
            if plus[i] & minus[j] == 0:
                assert plus[j] & minus[i] == 0
                clauses.append((-i - 1, -j - 1))
        load = 0
        for t in range(M):
            if bit(w, t) == bit(w, t + 1):
                sig = tuple(bit(w, t + 1 + 2 * q) for q in range(8, -1, -1))        # offsets 17, 15, ..., 1
                packed = sum(bit(w, t + 1 + 2 * q) << (2 * q + 1) for q in range(9))
                comp = sum((1 - bit(w, t + 1 + 2 * q)) << (2 * q + 1) for q in range(9))
                mult = 1 if weight is None else weight.get(min(packed, comp), 0)
                for r in range(mult):
                    buckets.setdefault((t, sig, r), []).append(i + 1)
                load += mult
        assert load == degree, 'unequal load'
    b = len(buckets)
    assert b % M == 0
    for t in range(M):
        assert sum(1 for s in buckets if s[0] == t) == b // M, 'unequal number of slots per cut'
    budget = b - k * degree
    assert budget >= 0
    var = n
    prev = ()
    for j, slot in enumerate(sorted(buckets)):
        mem = buckets[slot]
        for x, y in itertools.combinations(mem, 2):
            assert plus[x - 1] & minus[y - 1] == 0 and plus[y - 1] & minus[x - 1] == 0, 'compatible words in one slot'
        var += 1
        hole = var
        clauses.append(tuple(mem) + (hole,))
        for x in mem:
            clauses.append((-hole, -x))
        cap = min(j + 1, (slot[0] + 1) * budget // M)
        cur = tuple(range(var + 1, var + 1 + cap))
        var += cap
        clauses.append((-hole, cur[0]) if cur else (-hole,))
        for i, p in enumerate(prev):
            clauses.append((-p, cur[i]))
            clauses.append((-p, -hole, cur[i + 1]) if i + 1 < cap else (-p, -hole))
        prev = cur
    nseed = 0
    blocked = set()
    sizes = {}
    if seedfile != '-':
        maps = []
        for r_ in (False, True):
            V = [rev(w) if r_ else w for w in W]
            for t in range(P):
                maps.append([idx[rot(v, t)] for v in V])
        for line in open(seedfile, encoding='ascii').read().splitlines():
            core = tuple(int(x) for x in line.split())
            assert len(set(core)) == len(core) and all(0 <= x < n for x in core)
            assert unlabelable_masks(tuple((plus[i], minus[i]) for i in core)), 'seed is labelable'
            nseed += 1
            sizes[len(core)] = sizes.get(len(core), 0) + 1
            for p in maps:
                h = tuple(sorted(p[i] for i in core))
                if h not in blocked:
                    blocked.add(h)
                    clauses.append(tuple(-j - 1 for j in h))
    data = ('p cnf %d %d\n' % (var, len(clauses)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses)).encode('ascii')
    open(out, 'wb').write(data)
    digest = hashlib.sha256(data).hexdigest()
    if not quiet:
        print(f'  layer f={f}, k={k}: {n} words, {b} slots, hole budget {budget}, {nseed} seeds '
              f'(sizes {dict(sorted(sizes.items()))}) -> {len(blocked)} forbidden sets; '
              f'{var} variables, {len(clauses)} clauses', flush=True)
    return digest


if __name__ == '__main__':
    print(build(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]))
