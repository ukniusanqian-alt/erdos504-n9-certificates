#!/usr/bin/env python3
"""Re-verify the statement behind  T(17) <= 320  (every 321 points determine an angle >= 160 degrees):

    (**)  a labelable family with 17 one-flip words and exactly 132 three-flip words
          contains at most 147 five-flip words.

With the layer caps 17, 133, 155, 23 (run_all.py), five-flip + seven-flip <= 172 (run_323.py, which uses the
cap 155) and "133 three-flip words => at most 147 five-flip words" (run_322.py), a width-17 configuration has
    133 three-flip words:                        at most 17 + 133 + 147 + 23 = 320 points,
    132 three-flip words and 17 one-flip words:  at most 17 + 132 + 147 + 23 = 319 points   (this file),
    132 three-flip words, fewer one-flip words:  at most 16 + 132 + 172      = 320 points,
    at most 131 three-flip words:                at most 17 + 131 + 172      = 320 points.

    python3 verify/run_321.py [--data data321] [--proofs proofs] [--build build] [--jobs N] [--no-proofs]

(**) is obtained from two statements, A and B.  H is the set of three-flip words named by the unit clauses of
the formula of part A (21 words in the shipped data; the program prints them); a "shape" is an image of H
under one of the 68 rotations and reflections.

  A.  A labelable family with at least 132 three-flip words that contains a shape has at most 147 five-flip words.
  B.  The three-flip words of a labelable family with 17 one-flip words and exactly 132 three-flip words
      contain a shape.

What is checked (words and the meaning of "labelable" are those of words.py; nothing else is imported):

[1] One-flip layer.  The 34 one-flip words form one cycle under the rotation by one step, and a word and its
    rotation by one step are incompatible.  So 17 pairwise compatible one-flip words are every other word of
    the cycle: one of two sets, exchanged by the rotation by one step.  b/phase.txt names one of them, P.
    Exactly 34 of the 68 symmetries map P onto itself; the 17 rotations by an even number of steps are among them.
[2] partitions.txt: two partitions of the 884 three-flip words into 136 classes of pairwise incompatible
    words.  A labelable family has at most one word per class, so with at least 132 three-flip words at most
    four classes of each partition are empty, and with exactly 132 exactly four.
[3] Part A, a/seeds.txt: sets of three-flip words; each set and each of its images under the 68 symmetries is
    shown not to be labelable by the filtering of arc322.c (every image is filtered directly).
[4] Part A, a/group*.txt: sets G of three-flip words with a list `removed` of five-flip words and weighted rows,
    exactly as in run_322.py: for G and every image of G, every removed word is impossible next to G (this is
    skipped for an image that fails the filtering by itself: no labelable family contains it anyway), the rows
    consist of pairwise incompatible five-flip words, and the cost is < 148 * 10^8.  Hence a labelable family
    with at least 148 five-flip words contains no image of any G.
[5] Part A, a/formula.cnf: variables 1..884 = "this three-flip word is in the family"; five further variables
    per class: "the class is empty" and "at least r classes up to this one are empty" (r = 1, 2, 3, 4).  Every
    clause is identified as one of: two incompatible words; an image from [3]; an image from [4]; a clause that
    holds by the meaning of the class variables given "at most four empty classes"; or a unit clause "this word
    is in the family".  The words of the unit clauses form H.  The three-flip words of a labelable family with
    at least 132 three-flip words, at least 148 five-flip words and all words of H would satisfy every clause.
[6] the LRAT proof that a/formula.cnf is unsatisfiable is checked with rup.c.  This gives A for H, and for
    every shape by symmetry (the symmetry argument is the one of run_322.py and is checked again in [0]).
[7] Part B, b/seeds.txt: sets consisting of three-flip words and words of P.  Each set is shown not to be
    labelable by the filtering, and so is each of its images under the 68 symmetries (sets without a word of P)
    or under the 34 symmetries that keep P (sets with a word of P; the image of a word of P is again in P).
    So the three-flip part of every such image is not contained in a labelable family that contains P.
[8] Part B, b/formula.cnf: the same variables.  Every clause is identified as one of: two incompatible words;
    the three-flip part of an image from [7]; a clause that holds by the meaning of the class variables; a
    clause "not all of these words are in the family" whose words include a shape (a "target"); the single
    clause N saying that one of eight named classes of the first partition is empty; or a unit clause "this
    class of the first partition is not empty".  For N and these unit clauses it is checked that the rotation
    by two steps permutes the classes of the first partition in 8 cycles of length 17, that N names one class
    of each cycle (call the class reached from it by k rotations "column k" of its cycle), that the unit clauses
    only concern columns 1 to 4, and that every non-empty set S of at most four elements of Z_17 has an element
    s with s+1, s+2, s+3, s+4 not in S.  Consequence: let a labelable family have 17 one-flip and exactly 132
    three-flip words.  After a rotation by one step, if necessary, its one-flip words are P.  Its empty classes
    of the first partition (there are exactly four) occupy a set S of at most four columns; rotating the family
    by an even number of steps moves column s to column 0, after which N and the unit clauses hold.  The rotated
    family is labelable, contains P and has 132 three-flip words, and the other kinds of clauses hold for every
    such family.  So every clause except the targets holds, and if the formula is unsatisfiable, some target
    fails: the rotated family contains all its words, hence a shape, and so does the original family.
[9] the LRAT proof that b/formula.cnf is unsatisfiable is checked with rup.c.  This gives B.

Exit code: 0 only if every step passed; 2 with --no-proofs when all steps except [6] and [9] passed; 1 otherwise
(also for wrong command-line options).
"""
import argparse, concurrent.futures, ctypes, hashlib, itertools, lzma, multiprocessing, os, random, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import words

Q = 10 ** 8
CAP = 147
NMAX = 160
N1, N3, N5, NCLASS = 34, 884, 2244, 136
NV = N3 + 2 * 5 * NCLASS
PROOF_A, PROOF_B = '321-a.lrat.xz', '321-b.lrat.xz'
ARGS = None
G = {}                       # tables shared with the worker processes (fork)


class Failed(Exception):
    pass


def need(ok, *why):
    if not ok:
        raise Failed(' '.join(str(x) for x in why))


def ids(tokens, bound, what):
    need(all(t.isascii() and t.isdigit() and len(t) <= 6 for t in tokens), what, 'not a list of numbers')
    v = [int(t) for t in tokens]
    need(all(0 <= x < bound for x in v) and all(a < b for a, b in zip(v, v[1:])), what, 'numbers out of range or not increasing')
    return v


def read_lines(name):
    with open(os.path.join(ARGS.data, name), 'rb') as f:
        data = f.read()
    need(all(c in b'0123456789 -\nabcdefghijklmnopqrstuvwxyz' for c in set(data)) and data.endswith(b'\n'), name, 'unexpected bytes')
    return [ln.split() for ln in data.decode().split('\n')[:-1]], hashlib.sha256(data).hexdigest()


def load_kernel():
    lib = ctypes.CDLL(os.path.join(ARGS.build, 'arc322.so'))
    I, V = ctypes.c_int, ctypes.c_void_p
    lib.a_init.restype = None
    lib.a_filter.argtypes = [V, V, I, V]
    lib.a_filter.restype = I
    lib.a_extend.argtypes = [V, V, I, V, V, V, I, V]
    lib.a_extend.restype = I
    lib.a_init()
    return lib


def masks(vals):
    return (ctypes.c_uint64 * max(1, len(vals)))(*vals)


def impossible(lib, pm, D=None):
    """pm: list of (plus, minus).  True iff the filtering proves the family not labelable."""
    need(len(pm) <= NMAX, 'family too large for the kernel')
    if D is None:
        D = G.get('scratch') or G.setdefault('scratch', (ctypes.c_uint64 * (NMAX * NMAX))())
    r = lib.a_filter(masks([a for a, _ in pm]), masks([b for _, b in pm]), len(pm), D)
    need(r in (0, 1), 'kernel refused its input')
    return r == 0


def setup():
    """Words, masks, the 68 symmetries as permutations of the three layers, and the check behind the symmetry argument."""
    W = {f: words.all_words(f) for f in (1, 3, 5)}
    need(len(W[1]) == N1 and len(W[3]) == N3 and len(W[5]) == N5, 'unexpected number of words')
    for f in W:
        G['pm%d' % f] = [(words.plus_mask(w), words.minus_mask(w)) for w in W[f]]
    G['W1'] = W[1]
    index = {f: {w: i for i, w in enumerate(W[f])} for f in W}

    def image(m, g):
        return sum(1 << g[t] for t in range(words.P) if m >> t & 1)
    perms = []
    for refl in (0, 1):
        for r in range(words.P):
            s = (lambda w: words.rot(words.rev(w), r)) if refl else (lambda w: words.rot(w, r))
            g = [((32 - t) - r) % words.P if refl else (t - r) % words.P for t in range(words.P)]
            need(sorted(g) == list(range(words.P)), 'not a bijection')
            need(all(g[(t + 17) % words.P] == (g[t] + 17) % words.P for t in range(words.P)), 'does not commute with the half turn')
            need(all(words.cdist(g[a], g[b]) == words.cdist(a, b) for a in range(words.P) for b in range(words.P)), 'not distance-preserving')
            p = {}
            for f in (1, 3, 5):
                for w in W[f]:
                    need(s(w) in index[f], 'image is not a word of the layer')
                    need(words.plus_mask(s(w)) == image(words.plus_mask(w), g) and words.minus_mask(s(w)) == image(words.minus_mask(w), g),
                         'plus/minus sets are not carried by the map')
                p[f] = [index[f][s(w)] for w in W[f]]
                need(sorted(p[f]) == list(range(len(W[f]))), 'not a permutation')
            perms.append((p[1], p[3], p[5], refl, r))
    G['perms'] = perms
    need(len({tuple(p[1]) + tuple(p[2]) for p in perms}) == 68, 'the 68 symmetries are not distinct')
    # incompatibility of five-flip words as bit rows: bit u of inc5[v] <=> D(u, v) and D(v, u) are both empty
    pl = [a for a, _ in G['pm5']]
    mi = [b for _, b in G['pm5']]
    inc = []
    for v in range(N5):
        row = 0
        for u in range(N5):
            if u != v and not (pl[u] & mi[v]):
                need(not (pl[v] & mi[u]), 'D(u,v) empty but D(v,u) not')
                row |= 1 << u
        inc.append(row)
    G['inc5'] = inc


def self_test(lib):
    """The C filtering against the Python procedure of words.py on random families from the three layers:
    same verdict, same candidate sets; a_extend against a_filter; and the complete search as a one-sided control."""
    rng = random.Random(321)
    pool = G['pm1'] * 8 + G['pm3'] + G['pm5']
    D = (ctypes.c_uint64 * (NMAX * NMAX))()
    out = (ctypes.c_ubyte * 1)()
    seen = [0, 0]
    for trial in range(400):
        fam = []
        target = rng.randint(3, 9) if trial % 2 else rng.randint(10, 30)
        for _ in range(4000):
            c = rng.choice(pool)
            if c not in fam and all(a[0] & c[1] for a in fam):
                fam.append(c)
                if len(fam) == target:
                    break
        n = len(fam)
        E = [[fam[i][0] & fam[j][1] if i != j else 0 for j in range(n)] for i in range(n)]
        alive = words._propagate(E, n)
        got = impossible(lib, fam, D)
        need(got == (not alive), 'self-test: C filtering and words.py disagree')
        seen[got] += 1
        if alive:
            need(all(D[i * NMAX + j] == E[i][j] for i in range(n) for j in range(n) if i != j), 'self-test: candidate sets differ')
        elif n <= 9:
            need(words.unlabelable_masks(tuple(fam)), 'self-test: filtering rejects a family that the complete search accepts')
        if n >= 4:                                # the same family built as (n - 1 words) + 1
            base = fam[:-1]
            if not impossible(lib, base, D):
                r = lib.a_extend(masks([a for a, _ in base]), masks([b for _, b in base]), n - 1, D, masks([fam[-1][0]]), masks([fam[-1][1]]), 1, out)
                need(r == 0 and out[0] == (1 if alive else 0), 'self-test: a_extend and a_filter disagree')
    need(min(seen) >= 40, 'self-test: too few families of one kind', seen)
    return seen


def read_phase():
    """[1]: the one-flip layer and the set P."""
    lines, sha = read_lines('b/phase.txt')
    need(len(lines) == 1, 'b/phase.txt: one line expected')
    need(all(t.isascii() and t.isdigit() and len(t) <= 2 for t in lines[0]), 'b/phase.txt: not a list of numbers')
    ph = [int(t) for t in lines[0]]
    need(len(ph) == 17 and len(set(ph)) == 17 and all(0 <= x < N1 for x in ph), 'b/phase.txt: 17 distinct one-flip words expected')
    W1, pm1 = G['W1'], G['pm1']
    index = {w: i for i, w in enumerate(W1)}
    cyc = [index[words.rot(W1[0], t)] for t in range(N1)]
    need(sorted(cyc) == list(range(N1)), 'the one-flip words are not one cycle under the rotation by one step')
    for t in range(N1):
        u, v = cyc[t], cyc[(t + 1) % N1]
        need(not (pm1[u][0] & pm1[v][1]) and not (pm1[v][0] & pm1[u][1]), 'a one-flip word is compatible with its rotation by one step')
    P = set(ph)
    need(P in (set(cyc[0::2]), set(cyc[1::2])), 'b/phase.txt is not every other word of the cycle')
    other = set(range(N1)) - P
    keep = [k for k, p in enumerate(G['perms']) if {p[0][i] for i in P} == P]
    need(len(keep) == 34, 'unexpected number of symmetries keeping P')
    for k, p in enumerate(G['perms']):
        if not p[3] and p[4] % 2 == 0:
            need(k in keep, 'an even rotation does not keep P')
        if not p[3] and p[4] == 1:
            need({p[0][i] for i in other} == P, 'the rotation by one step does not exchange the two sets')
    G['phase'], G['phase_set'], G['keep'] = ph, P, keep
    return sha


def check_seed_a(T):
    """Part A: all images of one set of three-flip words; returns the set of images (sorted tuples)."""
    lib = G['lib']
    out = set()
    for p in G['perms']:
        S = tuple(sorted(p[1][i] for i in T))
        if S not in out:
            need(impossible(lib, [G['pm3'][i] for i in S]), 'a seed image survives the filtering')
            out.add(S)
    return out


def check_seed_b(T):
    """Part B: all images of one set of three-flip words and words of P (numbers 884 + k: the k-th word of phase.txt).
    Returns the three-flip parts of the images and whether the set contains a word of P."""
    lib = G['lib']
    T3 = [i for i in T if i < N3]
    T1 = [G['phase'][i - N3] for i in T if i >= N3]
    need(T3, 'a seed without three-flip words')
    out, seen = set(), set()
    for k in (G['keep'] if T1 else range(len(G['perms']))):
        p = G['perms'][k]
        S3 = tuple(sorted(p[1][i] for i in T3))
        S1 = tuple(sorted(p[0][i] for i in T1))
        if (S3, S1) in seen:
            continue
        seen.add((S3, S1))
        need(all(i in G['phase_set'] for i in S1), 'the image of a word of P is not in P')
        need(impossible(lib, [G['pm3'][i] for i in S3] + [G['pm1'][i] for i in S1]), 'a seed image survives the filtering')
        out.add(S3)
    return out, bool(T1), len(seen)


def check_cover(task):
    """One image of one group: (name, T, removed, rows, index of the symmetry)."""
    name, T, removed, rows, s = task
    lib = G['lib']
    _, p3, p5, _, _ = G['perms'][s]
    T = sorted(p3[i] for i in T)
    removed = [p5[v] for v in removed]
    pm3, pm5, inc = G['pm3'], G['pm5'], G['inc5']
    D = (ctypes.c_uint64 * (NMAX * NMAX))()
    fam = [pm3[i] for i in T]
    alone = not impossible(lib, fam, D)            # (if G itself is impossible, no labelable family contains it)
    if alone:
        out = (ctypes.c_ubyte * max(1, len(removed)))()
        r = lib.a_extend(masks([a for a, _ in fam]), masks([b for _, b in fam]), len(fam), D,
                         masks([pm5[v][0] for v in removed]), masks([pm5[v][1] for v in removed]), len(removed), out)
        need(r == 0, 'kernel refused its input')
        need(not any(out[:len(removed)]), name, 'a removed five-flip word survives next to the group')
    gone = set(removed)
    cover = [0] * N5
    cost = 0
    for w, row in rows:
        row = [p5[v] for v in row]
        m = sum(1 << v for v in row)
        need(all((m & ~(1 << v)) & ~inc[v] == 0 for v in row), name, 'a row contains two compatible words')
        cost += w
        for v in row:
            cover[v] += w
    cost += sum(max(0, Q - cover[v]) for v in range(N5) if v not in gone)
    need(cost < (CAP + 1) * Q, name, 'cost too large')
    return name, tuple(T), cost, alone


def check_large(task):
    """The kernel against the Python procedure of words.py on a group, alone and with one more word:
    same verdict and, when the family survives, the same candidate sets."""
    name, T, v = task
    fam = [G['pm3'][i] for i in T] + ([G['pm5'][v]] if v is not None else [])
    n = len(fam)
    D = (ctypes.c_uint64 * (NMAX * NMAX))()
    dead = impossible(G['lib'], fam, D)
    E = [[fam[i][0] & fam[j][1] if i != j else 0 for j in range(n)] for i in range(n)]
    alive = all(E[i][j] for i in range(n) for j in range(n) if i != j) and words._propagate(E, n)
    need(dead == (not alive), name, 'the kernel and words.py disagree on a large family')
    if alive:
        need(all(D[i * NMAX + j] == E[i][j] for i in range(n) for j in range(n) if i != j), name, 'candidate sets differ on a large family')
    return name, v, alive


def parse_group(name):
    lines, sha = read_lines(name)
    need(len(lines) >= 3 and all(lines) and lines[0][0] == 'three' and lines[1][0] == 'removed', name, 'unexpected layout')
    T = ids(lines[0][1:], N3, name)
    removed = ids(lines[1][1:], N5, name)
    need(1 <= len(T) < NMAX, name, 'group size')
    rows = []
    for ln in lines[2:]:
        need(len(ln) >= 3 and ln[0] == 'row' and ln[1].isascii() and ln[1].isdigit() and len(ln[1]) <= 9 and 0 < int(ln[1]) <= Q, name, 'bad row')
        rows.append((int(ln[1]), ids(ln[2:], N5, name)))
    return T, removed, rows, sha


def class_vars(p, j):
    """Variable 'class j of partition p is empty'; the next four are 'at least r classes up to j are empty'."""
    return N3 + 1 + 5 * NCLASS * p + 5 * j


def class_meaning(parts):
    """The clauses that hold by the meaning of the class variables when at most four classes are empty ([2])."""
    meaning = set()
    for p, classes in enumerate(parts):
        for j, T in enumerate(classes):
            h = class_vars(p, j)
            meaning.add(frozenset([h] + [i + 1 for i in T]))          # no word of the class: the class is empty
            for i in T:
                meaning.add(frozenset([-h, -(i + 1)]))                # empty: no word of the class
            meaning.add(frozenset([-h, h + 1]))                       # empty: at least one empty class so far
            if j:
                g = h - 5
                for r in (1, 2, 3, 4):
                    meaning.add(frozenset([-(g + r), h + r]))         # the count does not decrease
                    if r < 4:
                        meaning.add(frozenset([-(g + r), -h, h + r + 1]))
                    else:
                        meaning.add(frozenset([-(g + r), -h]))        # a fifth empty class cannot occur
    return meaning


def audit_formula(name, part, parts, forbidden, shapes=None):
    """Every clause of the formula must be justified.  part 'a': returns H; part 'b': shapes = the images of H."""
    with open(os.path.join(ARGS.data, name), 'rb') as f:
        raw = f.read()
    lines = raw.split(b'\n')
    need(lines[-1] == b'' and all(c in b'0123456789 -pcnf\n' for c in set(raw)), name, 'unexpected bytes')
    need(lines[0] == b'p cnf %d %d' % (NV, len(lines) - 2), name, 'header')

    def number(t):
        need(t.lstrip(b'-').isdigit() and t.count(b'-') <= 1 and len(t) <= 6, name, 'bad token')
        return int(t)
    pm3 = G['pm3']
    meaning = class_meaning(parts)
    if part == 'a':
        kinds = {'pairs': 0, 'seed images': 0, 'group images': 0, 'class variables': 0, 'words of H': 0}
    else:
        kinds = {'pairs': 0, 'seed images': 0, 'targets': 0, 'class variables': 0, 'N': 0, 'non-empty classes': 0}
    used_meaning = set()
    named, H, units, targets = None, set(), set(), set()
    first_empty = lambda x: N3 < x < class_vars(1, 0) and (x - N3 - 1) % 5 == 0     # 'class ... of the first partition is empty'
    for ln in lines[1:-1]:
        tok = ln.split(b' ')
        need(tok[-1] == b'0', name, 'clause without final 0')
        lits = [number(t) for t in tok[:-1]]
        need(lits and all(1 <= abs(x) <= NV for x in lits) and len(set(abs(x) for x in lits)) == len(lits), name, 'bad clause')
        if all(-N3 <= x < 0 for x in lits):
            S = tuple(sorted(-x - 1 for x in lits))
            if len(S) == 2 and not (pm3[S[0]][0] & pm3[S[1]][1]):
                kinds['pairs'] += 1
            elif S in forbidden:
                kinds[forbidden[S]] += 1
            else:
                need(part == 'b' and any(h <= set(S) for h in shapes), name, 'a clause of word variables that is none of the verified sets')
                need(S not in targets, name, 'a target occurs twice')
                targets.add(S)
                kinds['targets'] += 1
            continue
        c = frozenset(lits)
        if c in meaning:
            kinds['class variables'] += 1
            used_meaning.add(c)
            continue
        if part == 'a':
            need(len(lits) == 1 and 1 <= lits[0] <= N3, name, 'unjustified clause')
            need(lits[0] - 1 not in H, name, 'a unit clause occurs twice')
            H.add(lits[0] - 1)
            kinds['words of H'] += 1
            continue
        if len(lits) == 1 and lits[0] < 0:
            need(first_empty(-lits[0]), name, 'unjustified unit clause')
            units.add((-lits[0] - N3 - 1) // 5)
            kinds['non-empty classes'] += 1
            continue
        need(all(first_empty(x) for x in lits), name, 'unjustified clause')
        need(named is None, name, 'more than one clause of kind N')
        named = sorted((x - N3 - 1) // 5 for x in lits)
        kinds['N'] += 1
    sha = hashlib.sha256(raw).hexdigest()
    if part == 'a':
        need(H, name, 'no unit clauses')
        return kinds, len(lines) - 2, sorted(H), sha
    need(named is not None, name, 'clause N is missing')
    need(targets, name, 'no target')
    # N and the unit clauses: columns
    where = {tuple(T): j for j, T in enumerate(parts[0])}
    two = [p for p in G['perms'] if not p[3] and p[4] == 2]
    need(len(two) == 1, 'rotation by two steps not found')
    sigma = [where.get(tuple(sorted(two[0][1][i] for i in T))) for T in parts[0]]
    need(None not in sigma, 'the rotation by two steps does not map a class of the first partition onto a class')
    col = {}
    for e in named:
        c = e
        for k in range(17):
            need(c not in col, 'N names two classes of one cycle')
            col[c] = k
            c = sigma[c]
        need(c == e, 'a cycle of classes is not of length 17')
    need(len(col) == NCLASS and len(named) == 8, 'the cycles of the named classes do not cover the first partition')
    need(all(col[c] in (1, 2, 3, 4) for c in units), 'a unit clause concerns a class outside columns 1 to 4')
    gaps = 0
    for size in (1, 2, 3, 4):
        for S in itertools.combinations(range(17), size):
            need(any(all((s + d) % 17 not in S for d in (1, 2, 3, 4)) for s in S), 'gap property fails')
            gaps += 1
    return kinds, len(lines) - 2, named, sha, sorted(units), sorted(targets), gaps


def check_proof(formula, proof):
    proof = os.path.join(ARGS.proofs, proof)
    need(os.path.exists(proof), 'proof file not found:', proof)
    p = subprocess.Popen([os.path.join(ARGS.build, 'rup'), os.path.join(ARGS.data, formula)],
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    fed = True
    try:
        with lzma.open(proof, 'rb') as src:
            while True:
                block = src.read(1 << 20)
                if not block:
                    break
                p.stdin.write(block)
        p.stdin.close()
    except BrokenPipeError:                        # the checker has stopped reading: it has rejected the proof
        fed = False
        try:
            p.stdin.close()
        except OSError:
            pass
    except (lzma.LZMAError, EOFError) as e:
        p.kill()
        p.wait()
        raise Failed('the proof file is damaged: ' + type(e).__name__)
    res = p.stdout.read().decode(errors='replace').strip()
    err = p.stderr.read().decode(errors='replace').strip()
    need(p.wait() == 0 and fed and res.startswith('VERIFIED'), 'the proof was rejected:', err or res)
    return res


def init_worker():
    G['lib'] = load_kernel()


def run():
    t0 = time.time()
    print('[0] build, words, symmetries, self-test', flush=True)
    os.makedirs(ARGS.build, exist_ok=True)
    for flags, name, src in ((['-shared', '-fPIC'], 'arc322.so', 'arc322.c'), ([], 'rup', 'rup.c')):
        tmp = os.path.join(ARGS.build, '%s.tmp%d' % (name, os.getpid()))     # renamed when complete: two runs sharing
        subprocess.run(['cc', '-std=gnu11', '-O2'] + flags + ['-o', tmp, os.path.join(HERE, src)], check=True)
        os.replace(tmp, os.path.join(ARGS.build, name))                    # --build never see a half-written file
    setup()
    G['lib'] = load_kernel()
    seen = self_test(G['lib'])
    print(f'  34 one-flip, 884 three-flip and 2244 five-flip words; 68 symmetries, each carried by a distance-preserving map of Z_34;\n'
          f'  C filtering = words.py on 400 random families ({seen[1]} impossible, {seen[0]} surviving): ok', flush=True)
    print('[1] one-flip layer', flush=True)
    sha = read_phase()
    print(f'  17 pairwise compatible one-flip words are one of two sets, exchanged by the rotation by one step;\n'
          f'  P = words {sorted(G["phase_set"])}, kept by 34 symmetries (sha256 {sha[:16]})', flush=True)
    print('[2] partitions', flush=True)
    lines, sha = read_lines('partitions.txt')
    parts = [[], []]
    for ln in lines:
        need(len(ln) >= 2 and ln[0] in ('0', '1'), 'partitions.txt: bad line')
        parts[int(ln[0])].append(ids(ln[1:], N3, 'partitions.txt'))
    pm3 = G['pm3']
    for P_ in parts:
        need(len(P_) == NCLASS and sorted(i for T in P_ for i in T) == list(range(N3)), 'not a partition into 136 classes')
        need(all(not (pm3[i][0] & pm3[j][1]) and not (pm3[j][0] & pm3[i][1]) for T in P_ for i, j in itertools.combinations(T, 2)),
             'two compatible words in one class')
    print(f'  two partitions of the 884 three-flip words into 136 classes of pairwise incompatible words (sha256 {sha[:16]})', flush=True)
    # a worker that dies makes the executor raise instead of waiting for ever
    pool = concurrent.futures.ProcessPoolExecutor(max(1, ARGS.jobs), mp_context=multiprocessing.get_context('fork'), initializer=init_worker)
    try:
        forbidden_a, forbidden_b = {}, {}
        print('[3] part A: seeds', flush=True)
        lines, sha = read_lines('a/seeds.txt')
        seeds = [ids(ln, N3, 'a/seeds.txt') for ln in lines]
        need(seeds and all(len(T) >= 2 for T in seeds), 'a/seeds.txt: empty line')
        done = 0
        for imgs in pool.map(check_seed_a, seeds, chunksize=8):
            done += 1
            for S in imgs:
                forbidden_a[S] = 'seed images'
        need(done == len(seeds), 'not every seed was checked')
        print(f'  {len(seeds)} sets of {min(map(len, seeds))} to {max(map(len, seeds))} three-flip words, {len(forbidden_a)} distinct images: '
              f'none is labelable (sha256 {sha[:16]})  [{time.time() - t0:.0f} s]', flush=True)
        print('[4] part A: groups', flush=True)
        names = sorted('a/' + n for n in os.listdir(os.path.join(ARGS.data, 'a')) if n.startswith('group') and n.endswith('.txt'))
        need(names, 'no group files')
        tasks, large = [], []
        info = {}
        for k, name in enumerate(names):
            T, removed, rows, sha = parse_group(name)
            info[name] = [len(T), len(removed), len(rows), sha, set(), set(), 0, 0]
            tasks += [(name, T, removed, rows, s) for s in range(len(G['perms']))]
            if k % 8 == 0:
                gone = set(removed)
                free = [v for v in range(N5) if v not in gone]
                large += [(name, T, None), (name, T, removed[0] if removed else None), (name, T, free[len(free) // 2])]
        big = list(pool.map(check_large, large))                      # submitted first: these are the slow ones
        need(len(big) == len(large), 'not every large family was compared')
        for name, S, cost, alone in pool.map(check_cover, tasks, chunksize=2):
            info[name][4].add(S)
            info[name][5].add(cost)
            info[name][6] += 1
            info[name][7] += alone
            forbidden_a.setdefault(S, 'group images')
        hsh = hashlib.sha256()
        worst, fails = 0, 0
        for name in names:
            a, b, c, sha, imgs, costs, count, alone = info[name]
            need(count == len(G['perms']) and len(costs) == 1, name, 'an image was not checked, or the cost differs between images')
            worst = max(worst, costs.pop())
            fails += count - alone
            hsh.update(bytes.fromhex(sha))
        sizes = [i[0] for i in info.values()]
        note = '' if not fails else f' ({fails} images fail the filtering by themselves)'
        print(f'  {len(names)} groups of {min(sizes)} to {max(sizes)} three-flip words, {min(i[1] for i in info.values())} to {max(i[1] for i in info.values())} '
              f'five-flip words removed, {sum(i[2] for i in info.values())} rows in all;\n'
              f'  all {len(tasks)} images checked ({sum(len(i[4]) for i in info.values())} distinct){note}; largest cost {worst} < {CAP + 1}e8: '
              f'at most {worst // Q} five-flip words next to any of them\n  (sha256 of the {len(names)} file digests {hsh.hexdigest()[:16]})', flush=True)
        print(f'  kernel = words.py on {len(big)} families of {min(len(t[1]) for t in large)} to {max(len(t[1]) for t in large) + 1} words '
              f'({sum(1 for x in big if x[2])} survive)  [{time.time() - t0:.0f} s]', flush=True)
        print('[5] part A: formula', flush=True)
        kinds, nc, H, sha_a = audit_formula('a/formula.cnf', 'a', parts, forbidden_a)
        print(f'  {NV} variables, {nc} clauses, sha256 {sha_a}\n  every clause accounted for: ' + ', '.join(f'{k} {v}' for k, v in kinds.items()) +
              f'\n  H = {H}', flush=True)
        shapes = {frozenset(p[1][i] for i in H) for p in G['perms']}
        if not ARGS.no_proofs:
            print('[6] part A: proof', flush=True)
            print('  ' + check_proof('a/formula.cnf', PROOF_A) + f'  [{time.time() - t0:.0f} s]', flush=True)
        print('[7] part B: seeds', flush=True)
        lines, sha = read_lines('b/seeds.txt')
        seeds = [ids(ln, N3 + 17, 'b/seeds.txt') for ln in lines]
        need(seeds and all(len(T) >= 2 for T in seeds), 'b/seeds.txt: empty line')
        done = mixed = images = 0
        for imgs, with_p, count in pool.map(check_seed_b, seeds, chunksize=8):
            done += 1
            mixed += with_p
            images += count
            for S in imgs:
                forbidden_b[S] = 'seed images'
        need(done == len(seeds), 'not every seed was checked')
        print(f'  {len(seeds)} sets of {min(map(len, seeds))} to {max(map(len, seeds))} words, {mixed} of them with words of P; {images} images filtered, '
              f'none is labelable;\n  {len(forbidden_b)} distinct three-flip parts (sha256 {sha[:16]})  [{time.time() - t0:.0f} s]', flush=True)
    finally:
        try:
            pool.shutdown(wait=False, cancel_futures=True)
        except TypeError:                           # Python 3.8 has no cancel_futures
            pool.shutdown(wait=False)
    print('[8] part B: formula', flush=True)
    kinds, nc, named, sha_b, units, targets, gaps = audit_formula('b/formula.cnf', 'b', parts, forbidden_b, shapes)
    print(f'  {NV} variables, {nc} clauses, sha256 {sha_b}\n  every clause accounted for: ' + ', '.join(f'{k} {v}' for k, v in kinds.items()) +
          f'\n  {len(shapes)} shapes; each of the {len(targets)} targets ({min(map(len, targets))} to {max(map(len, targets))} words) includes a shape;\n'
          f'  N names the classes {named} of the first partition, one in each of the 8 cycles of the rotation by two steps;\n'
          f'  the {len(units)} unit clauses concern columns 1 to 4; gap property checked for {gaps} sets of columns', flush=True)
    if ARGS.no_proofs:
        print('\nINCOMPLETE: the certificates and the formulas passed; the proofs were not checked (--no-proofs).')
        return 2
    print('[9] part B: proof', flush=True)
    print('  ' + check_proof('b/formula.cnf', PROOF_B) + f'  [{time.time() - t0:.0f} s]', flush=True)
    print('\nALL CHECKS PASSED.')
    print(f'Checked:  17 one-flip words and exactly 132 three-flip words  =>  at most {CAP} five-flip words.')
    print('With the caps 17, 133, 155, 23 (run_all.py), five-flip + seven-flip <= 172 (run_323.py) and')
    print('"133 three-flip words => at most 147 five-flip words" (run_322.py), not re-checked here:')
    print(f'  133 three-flip words: at most 17 + 133 + 147 + 23 = 320;   132 and 17 one-flip words: at most 17 + 132 + {CAP} + 23 = {172 + CAP};')
    print('  132 and fewer one-flip words: at most 16 + 132 + 172 = 320;   at most 131: at most 17 + 131 + 172 = 320.')
    print('Hence a width-17 configuration has at most 320 points.')
    return 0


def main():
    global ARGS
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data321'))
    ap.add_argument('--proofs', default=os.path.join(root, 'proofs'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    ap.add_argument('--no-proofs', action='store_true', help='re-check the certificates and the formulas only')
    try:
        ARGS = ap.parse_args()
    except SystemExit as e:                         # argparse exits with 2 on a usage error; 2 means something else here
        return 1 if e.code else 0
    try:
        return run()
    except Failed as e:
        print('NOT VERIFIED:', e)
        return 1
    except Exception as e:                          # unreadable data, a dead worker, a missing compiler, ...
        print('NOT VERIFIED:', type(e).__name__, e)
        return 1


if __name__ == '__main__':
    sys.exit(main())
