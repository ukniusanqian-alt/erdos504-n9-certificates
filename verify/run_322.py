#!/usr/bin/env python3
"""Re-verify the statement behind  T(17) <= 321  (every 322 points determine an angle >= 160 degrees):

    (*)  a labelable family with 133 three-flip words contains at most 147 five-flip words.

With the layer caps 17, 133, 23 (run_all.py) and five-flip + seven-flip <= 172 (run_323.py):
133 three-flip words give at most 17 + 133 + 147 + 23 = 320 points, fewer give at most 17 + 132 + 172 = 321.

    python3 verify/run_322.py [--data data322] [--proofs proofs] [--build build] [--jobs N] [--no-proofs]

What is checked (words and the meaning of "labelable" are those of words.py; nothing else is imported):

[1] seeds.txt: 823 sets of three-flip words.  Each set and each of its images under the 68 rotations and
    reflections is shown not to be labelable by the filtering of arc322.c (every image is filtered directly).
[2] group*.txt: four sets G of three-flip words, each with a list `removed` of five-flip words and a list of
    weighted rows.  For G and for every image of G under the 68 symmetries (the lists are carried along):
      - every removed word v: G together with v is not labelable (filtering);
      - every row consists of pairwise incompatible five-flip words, so a labelable family has at most one
        word in each row;
      - cost := sum of the weights + sum over the five-flip words v that are not removed of
        max(0, Q - weight of the rows through v), Q = 10^8; it is checked that cost < 148 Q.
    If a labelable family contains G, its five-flip words S are not removed, and
        |S| Q <= sum over v in S of (row weight through v + top-up of v) <= cost < 148 Q,
    so |S| <= 147.  Hence a labelable family with at least 148 five-flip words contains no image of any G.
[3] partitions.txt: two partitions of the 884 three-flip words into 136 classes of pairwise incompatible
    words.  A labelable family has at most one word per class, so with 133 three-flip words exactly three
    classes of each partition are empty.
[4] formula.cnf: variables 1..884 = "this three-flip word is in the family"; four further variables per
    class: "the class is empty" and "at least r classes up to this one are empty" (r = 1, 2, 3).  Every clause
    is identified as one of: two incompatible words; a set from [1]; an image from [2]; a clause that holds
    by the meaning of the class variables given [3]; or the single clause N saying that one of eight named
    classes of the first partition is empty.  For N it is checked that the rotations by an even number of
    steps permute the classes of the first partition and that every class can be moved onto a named one.
    Symmetry: for each of the 68 maps s the program checks that there is a distance-preserving map g of Z_34
    commuting with t -> t + 17 such that plus(s(w)) = g(plus(w)) and minus(s(w)) = g(minus(w)) for every word;
    then d'(s(u), s(v)) = g(d(u, v)) is a labelling of the image family.  So if a labelable family with 133
    three-flip and at least 148 five-flip words existed, then, after discarding its words of the other two
    layers (a subfamily of a labelable family is labelable), a rotated copy would satisfy N as well, and its
    three-flip words would satisfy the whole formula.  (Only the 17 even rotations are needed for this; the
    images in [1] and [2] are all filtered directly.)
[5] the LRAT proof that formula.cnf is unsatisfiable is checked with rup.c.

Exit code: 0 only if all five steps passed; 2 with --no-proofs when steps [0]-[4] passed; 1 otherwise.
"""
import argparse, concurrent.futures, ctypes, hashlib, itertools, lzma, multiprocessing, os, random, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import words

Q = 10 ** 8
CAP = 147
NMAX = 160
N3, N5, NCLASS = 884, 2244, 136
PROOF = '322-b133.lrat.xz'
ARGS = None
G = {}                       # tables shared with the worker processes (fork)


class Failed(Exception):
    pass


def need(ok, *why):
    if not ok:
        raise Failed(' '.join(str(x) for x in why))


def ids(tokens, bound, what):
    need(all(t.isascii() and t.isdigit() for t in tokens), what, 'not a list of numbers')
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
    U, I, V = ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_void_p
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
    """Words, masks, the 68 symmetries as permutations of both layers, and the check behind the symmetry argument."""
    W = {3: words.all_words(3), 5: words.all_words(5)}
    need(len(W[3]) == N3 and len(W[5]) == N5, 'unexpected number of words')
    G['pm3'] = [(words.plus_mask(w), words.minus_mask(w)) for w in W[3]]
    G['pm5'] = [(words.plus_mask(w), words.minus_mask(w)) for w in W[5]]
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
            for f in (3, 5):
                for w in W[f]:
                    need(s(w) in index[f], 'image is not a word of the layer')
                    need(words.plus_mask(s(w)) == image(words.plus_mask(w), g) and words.minus_mask(s(w)) == image(words.minus_mask(w), g),
                         'plus/minus sets are not carried by the map')
                p[f] = [index[f][s(w)] for w in W[f]]
                need(sorted(p[f]) == list(range(len(W[f]))), 'not a permutation')
            perms.append((p[3], p[5], refl, r))
    G['perms'] = perms
    need(len({tuple(p[0]) + tuple(p[1]) for p in perms}) == 68, 'the 68 symmetries are not distinct')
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
    """The C filtering against the Python procedure of words.py on random families from both layers:
    same verdict, same candidate sets; a_extend against a_filter; and the complete search as a one-sided control."""
    rng = random.Random(322)
    pool = G['pm3'] + G['pm5']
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


def check_seed(T):
    """All images of one seed; returns the set of images (sorted tuples)."""
    lib = G['lib']
    out = set()
    for p3, _, _, _ in G['perms']:
        S = tuple(sorted(p3[i] for i in T))
        if S not in out:
            need(impossible(lib, [G['pm3'][i] for i in S]), 'a seed image survives the filtering')
            out.add(S)
    return out


def check_cover(task):
    """One image of one group: (name, T, removed, rows, index of the symmetry)."""
    name, T, removed, rows, s = task
    lib = G['lib']
    p3, p5, _, _ = G['perms'][s]
    T = sorted(p3[i] for i in T)
    removed = [p5[v] for v in removed]
    pm3, pm5, inc = G['pm3'], G['pm5'], G['inc5']
    D = (ctypes.c_uint64 * (NMAX * NMAX))()
    fam = [pm3[i] for i in T]
    alone = not impossible(lib, fam, D)            # (if G itself is impossible, no labelable family contains it)
    if alone:
        out = (ctypes.c_ubyte * len(removed))()
        r = lib.a_extend(masks([a for a, _ in fam]), masks([b for _, b in fam]), len(fam), D,
                         masks([pm5[v][0] for v in removed]), masks([pm5[v][1] for v in removed]), len(removed), out)
        need(r == 0, 'kernel refused its input')
        need(not any(out), name, 'a removed five-flip word survives next to the group')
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
        need(len(ln) >= 3 and ln[0] == 'row' and ln[1].isascii() and ln[1].isdigit() and 0 < int(ln[1]) <= Q, name, 'bad row')
        rows.append((int(ln[1]), ids(ln[2:], N5, name)))
    return T, removed, rows, sha


def class_vars(p, j):
    """Variable 'class j of partition p is empty'; the next three are 'at least r classes up to j are empty'."""
    return N3 + 1 + 4 * NCLASS * p + 4 * j


def audit_formula(parts, forbidden):
    """Every clause of formula.cnf must be justified.  Returns the counts by kind."""
    path = os.path.join(ARGS.data, 'formula.cnf')
    with open(path, 'rb') as f:
        raw = f.read()
    lines = raw.split(b'\n')
    need(lines[-1] == b'' and all(c in b'0123456789 -pcnf\n' for c in set(raw)), 'formula.cnf: unexpected bytes')
    nv = N3 + 2 * 4 * NCLASS
    need(lines[0] == b'p cnf %d %d' % (nv, len(lines) - 2), 'formula.cnf: header')

    def number(t):
        need(t.lstrip(b'-').isdigit() and t.count(b'-') <= 1 and len(t) <= 6, 'formula.cnf: bad token')
        return int(t)
    pm3 = G['pm3']
    meaning = set()                                # clauses that hold by the meaning of the class variables
    for p, classes in enumerate(parts):
        for j, T in enumerate(classes):
            h = class_vars(p, j)
            meaning.add(frozenset([h] + [i + 1 for i in T]))          # no word of the class: the class is empty
            for i in T:
                meaning.add(frozenset([-h, -(i + 1)]))                # empty: no word of the class
            meaning.add(frozenset([-h, h + 1]))                       # empty: at least one empty class so far
            if j:
                g = h - 4
                for r in (1, 2, 3):
                    meaning.add(frozenset([-(g + r), h + r]))         # the count does not decrease
                    if r < 3:
                        meaning.add(frozenset([-(g + r), -h, h + r + 1]))
                    else:
                        meaning.add(frozenset([-(g + r), -h]))        # a fourth empty class cannot occur ([3])
    kinds = {'pairs': 0, 'seed images': 0, 'group images': 0, 'class variables': 0, 'N': 0}
    used_meaning = set()
    named = None
    for ln in lines[1:-1]:
        tok = ln.split(b' ')
        need(tok[-1] == b'0', 'formula.cnf: clause without final 0')
        lits = [number(t) for t in tok[:-1]]
        need(lits and all(1 <= abs(x) <= nv for x in lits) and len(set(abs(x) for x in lits)) == len(lits), 'formula.cnf: bad clause')
        if all(-N3 <= x < 0 for x in lits):
            S = tuple(sorted(-x - 1 for x in lits))
            if len(S) == 2 and not (pm3[S[0]][0] & pm3[S[1]][1]):
                kinds['pairs'] += 1
            else:
                need(S in forbidden, 'formula.cnf: a clause of word variables that is none of the verified sets')
                kinds[forbidden[S]] += 1
            continue
        c = frozenset(lits)
        if c in meaning:
            kinds['class variables'] += 1
            used_meaning.add(c)
            continue
        need(all(x > N3 and x < class_vars(1, 0) and (x - N3 - 1) % 4 == 0 for x in lits), 'formula.cnf: unjustified clause')
        need(named is None, 'formula.cnf: more than one clause of kind N')
        named = sorted((x - N3 - 1) // 4 for x in lits)
        kinds['N'] += 1
    need(named is not None, 'formula.cnf: clause N is missing')
    # N: even rotations permute the classes of the first partition, and every class can be moved onto a named one
    where = {tuple(T): j for j, T in enumerate(parts[0])}
    reach = set()
    for p3, _, refl, r in G['perms']:
        if refl or r % 2:
            continue
        for j, T in enumerate(parts[0]):
            S = tuple(sorted(p3[i] for i in T))
            need(S in where, 'an even rotation does not map a class of the first partition onto a class')
            if where[S] in named:
                reach.add(j)
    need(reach == set(range(NCLASS)), 'some class of the first partition cannot be rotated onto a named class')
    return kinds, len(lines) - 2, named, hashlib.sha256(raw).hexdigest(), len(meaning - used_meaning)


def check_proof():
    proof = os.path.join(ARGS.proofs, PROOF)
    need(os.path.exists(proof), 'proof file not found:', proof)
    p = subprocess.Popen([os.path.join(ARGS.build, 'rup'), os.path.join(ARGS.data, 'formula.cnf')],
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
    subprocess.run(['cc', '-std=gnu11', '-O2', '-shared', '-fPIC', '-o', os.path.join(ARGS.build, 'arc322.so'), os.path.join(HERE, 'arc322.c')], check=True)
    subprocess.run(['cc', '-std=gnu11', '-O2', '-o', os.path.join(ARGS.build, 'rup'), os.path.join(HERE, 'rup.c')], check=True)
    setup()
    G['lib'] = load_kernel()
    seen = self_test(G['lib'])
    print(f'  884 three-flip and 2244 five-flip words; 68 symmetries, each carried by a distance-preserving map of Z_34;\n'
          f'  C filtering = words.py on 400 random families ({seen[1]} impossible, {seen[0]} surviving): ok', flush=True)
    # a worker that dies makes the executor raise instead of waiting for ever
    pool = concurrent.futures.ProcessPoolExecutor(max(1, ARGS.jobs), mp_context=multiprocessing.get_context('fork'), initializer=init_worker)
    try:
        forbidden = {}
        print('[1] seeds', flush=True)
        lines, sha = read_lines('seeds.txt')
        seeds = [ids(ln, N3, 'seeds.txt') for ln in lines]
        need(all(len(T) >= 2 for T in seeds), 'seeds.txt: empty line')
        done = 0
        for imgs in pool.map(check_seed, seeds, chunksize=8):
            done += 1
            for S in imgs:
                forbidden[S] = 'seed images'
        need(done == len(seeds), 'not every seed was checked')
        print(f'  {len(seeds)} sets of {min(map(len, seeds))} to {max(map(len, seeds))} three-flip words, {len(forbidden)} distinct images: '
              f'none is labelable (sha256 {sha[:16]})  [{time.time() - t0:.0f} s]', flush=True)
        print('[2] groups', flush=True)
        names = sorted(n for n in os.listdir(ARGS.data) if n.startswith('group') and n.endswith('.txt'))
        need(names, 'no group files')
        tasks, large = [], []
        info = {}
        for name in names:
            T, removed, rows, sha = parse_group(name)
            info[name] = [len(T), len(removed), len(rows), sha, set(), set(), 0, 0]
            tasks += [(name, T, removed, rows, s) for s in range(len(G['perms']))]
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
            forbidden.setdefault(S, 'group images')
        for name in names:
            a, b, c, sha, imgs, costs, count, alone = info[name]
            need(count == len(G['perms']) and len(costs) == 1, name, 'an image was not checked, or the cost differs between images')
            cost = costs.pop()
            note = '' if alone == count else f' ({count - alone} images fail the filtering by themselves)'
            print(f'  {name}: {a} three-flip words, {b} five-flip words removed, {c} rows, cost {cost} < {CAP + 1}e8; '
                  f'{count} images checked ({len(imgs)} distinct){note}: at most {cost // Q} five-flip words next to it (sha256 {sha[:16]})', flush=True)
        print(f'  kernel = words.py on {len(big)} families of {min(i[0] for i in info.values())} to {max(i[0] for i in info.values()) + 1} words '
              f'(each group alone and with one more word; {sum(1 for x in big if x[2])} survive)  [{time.time() - t0:.0f} s]', flush=True)
    finally:
        try:
            pool.shutdown(wait=False, cancel_futures=True)
        except TypeError:                           # Python 3.8 has no cancel_futures
            pool.shutdown(wait=False)
    print('[3] partitions', flush=True)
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
    print('[4] formula', flush=True)
    kinds, nc, named, sha, unused = audit_formula(parts, forbidden)
    print(f'  {N3 + 8 * NCLASS} variables, {nc} clauses, sha256 {sha}\n  every clause accounted for: ' + ', '.join(f'{k} {v}' for k, v in kinds.items()) +
          f'\n  N names the classes {named} of the first partition; every class is an even rotation of one of them', flush=True)
    if ARGS.no_proofs:
        print('\nINCOMPLETE: the certificates and the formula passed; the proof was not checked (--no-proofs).')
        return 2
    print('[5] proof', flush=True)
    print('  ' + check_proof() + f'  [{time.time() - t0:.0f} s]', flush=True)
    print('\nALL CHECKS PASSED.')
    print(f'Checked:  133 three-flip words  =>  at most {CAP} five-flip words.')
    print('With the caps 17, 133, 23 (run_all.py) and five-flip + seven-flip <= 172 (run_323.py), not re-checked here:')
    print(f'133 three-flip words give at most 17 + 133 + {CAP} + 23 = {173 + CAP} points, fewer give at most 17 + 132 + 172 = 321.')
    print('Hence a width-17 configuration has at most 321 points.')
    return 0


def main():
    global ARGS
    ap = argparse.ArgumentParser()
    root = os.path.dirname(HERE)
    ap.add_argument('--data', default=os.path.join(root, 'data322'))
    ap.add_argument('--proofs', default=os.path.join(root, 'proofs'))
    ap.add_argument('--build', default=os.path.join(root, 'build'))
    ap.add_argument('--jobs', type=int, default=min(12, os.cpu_count() or 1))
    ap.add_argument('--no-proofs', action='store_true', help='re-check the certificates and the formula only')
    ARGS = ap.parse_args()
    os.makedirs(ARGS.build, exist_ok=True)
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
