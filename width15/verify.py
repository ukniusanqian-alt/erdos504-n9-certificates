#!/usr/bin/env python3
"""Stand-alone verifier for the per-layer caps of width 15 (README.md in this directory has the statements and proofs).

It shares no code with the programs that found the data.  It needs Python 3 with python-sat (used only as an
untrusted proof generator) and the two small C programs next to it:

    cc -O2 -o drup drup.c
    cc -O2 -o corecheck corecheck.c

    python3 verify.py count M F                slot count: an upper bound for the layer with F flips (no data needed)
    python3 verify.py LAYER witness            lower bound: the family in LAYER/witness.json with its explicit labelling
    python3 verify.py LAYER cores              every line of LAYER/cores.txt is an unlabelable set of words
    python3 verify.py LAYER sanity             no core lies inside the witness family or one of its images
    python3 verify.py LAYER events [workers]   upper bound: the refutations, each re-derived and checked by ./drup
    python3 verify.py LAYER all [workers]

LAYER is a directory (layer3, layer5) containing params.txt ("M F T": width, flips, target), cores.txt or
cores.txt.xz, order.txt and witness.json.  "events" proves that no labelable family has T words.
"events" writes LAYER/results.txt and may be interrupted and resumed: a line of that file is reused only if it
carries the tag of the present formula and order (so results for other data are never taken over).
Needs Linux or macOS (the workers are forked).

What is trusted: this file (the definition of the words and of the formula, the bookkeeping), corecheck.c and drup.c.
The SAT solver is not trusted: every refutation it produces is replayed by drup.c, which only uses unit propagation.

Definitions:
  P = 2M.  A word is a 0/1 string w on Z_P with w(t+M) = 1 - w(t).  Cut t (0 <= t < M) is a flip of w if w(t) != w(t+1).
  The layer consists of the words with exactly F flips, no two of them at cyclically adjacent cuts.
  Words are numbered 0,1,2,... by increasing value of the number with binary digits w(M-1)...w(1)w(0).
  plus(w) = {t : w(t) = w(t+1) = 1},  minus(w) = {t : w(t) = w(t+1) = 0},  D(u,v) = plus(u) & minus(v).
  A set of words is labelable if one can choose d(x,y) in D(x,y) for all ordered pairs, with d(y,x) = d(x,y) + M,
  such that for all distinct x,y,z the point d(x,y) lies on a shortest arc of Z_P from d(x,z) to d(z,y).

Formula for the target T (variables 1..n = "word i-1 is in the family", then auxiliary variables):
  (a) not both u and v, whenever D(u,v) is empty;
  (b) the slot encoding of "at least T words" (slot_clauses below; Lemmas 1 and 2 of the README);
  (c) for every line of cores.txt: not all of these words.
If a labelable family with at least T words existed, a rotation of it would satisfy (a), (b), (c).
The events show that the formula is unsatisfiable: for the i-th word w of order.txt,
  formula + "none of the first i-1 words" + "w"  is refuted; finally  formula + "none of the listed words"  is refuted.
"""
import sys, os, time, json, hashlib, lzma, subprocess, tempfile, multiprocessing
from concurrent.futures import ProcessPoolExecutor, as_completed
from concurrent.futures.process import BrokenProcessPool


def require(cond, msg):
    """Every check goes through here (no assert statements, so `python -O` cannot switch a check off)."""
    if not cond:
        print('FAILED: ' + msg); sys.exit(1)


HERE = os.path.dirname(os.path.abspath(__file__))           # drup and corecheck are expected here
if len(sys.argv) > 3 and sys.argv[1] == 'count':
    DATA = None; M, F, T = int(sys.argv[2]), int(sys.argv[3]), 0
elif len(sys.argv) > 2:
    DATA = os.path.abspath(sys.argv[1])
    M, F, T = (int(x) for x in open(os.path.join(DATA, 'params.txt')).read().split())
else:
    print(__doc__); sys.exit(2)
P = 2 * M


def bit(w, t):
    return (w >> (t % P)) & 1


def layer_words():
    out = []
    for a in range(1 << M):
        w = a | ((~a & ((1 << M) - 1)) << M)
        flip = [bit(w, t) != bit(w, t + 1) for t in range(M)]
        if sum(flip) == F and not any(flip[t] and flip[t - 1] for t in range(M)):
            out.append(w)
    return out


def plus(w):
    return sum(1 << t for t in range(P) if bit(w, t) == 1 and bit(w, t + 1) == 1)


def minus(w):
    return sum(1 << t for t in range(P) if bit(w, t) == 0 and bit(w, t + 1) == 0)


def cdist(a, b):
    d = abs(a - b) % P
    return min(d, P - d)


def on_arc(c, a, b):
    """c lies on a shortest arc from a to b"""
    return cdist(a, c) + cdist(c, b) == cdist(a, b)


def pair_clauses(W):
    pl = [plus(w) for w in W]; mi = [minus(w) for w in W]; n = len(W)
    return [[-(i + 1), -(j + 1)] for i in range(n) for j in range(i + 1, n) if not pl[i] & mi[j]]


def slot_table(W):
    """Slots: for a cut t and a word w that does not flip at t, the slot of w at t is (t, letters of w at t+1, t+3, ..., t+M).
    Returns {slot: [variables of its words]}.  Asserts what the counting needs: every word lies in exactly M-F slots,
    every cut has the same number of slots, and two words in one slot are incompatible (Lemma 1 of the README)."""
    slots = {}
    for i, w in enumerate(W):
        load = 0
        for t in range(M):
            if bit(w, t) == bit(w, t + 1):
                sig = tuple(bit(w, t + 1 + 2 * q) for q in range((M - 1) // 2, -1, -1))
                slots.setdefault((t, sig), []).append(i + 1); load += 1
        require(load == M - F, 'a word is not in exactly M-F slots')
    per_cut = [sum(1 for s in slots if s[0] == t) for t in range(M)]
    require(len(set(per_cut)) == 1, 'every cut must have the same number of slots')
    pl = [plus(w) for w in W]; mi = [minus(w) for w in W]
    for mem in slots.values():
        for a in mem:
            for b in mem:
                require(a == b or not pl[a - 1] & mi[b - 1], 'two compatible words in one slot')
    return slots


def slot_clauses(W, target):
    """A family of k pairwise compatible words has at most one word per slot, so it leaves exactly #slots - k(M-F)
    slots empty:  at least `target` words  <=>  at most `budget` empty slots.
    Cycle lemma (Lemma 2): some rotation of the family has, for every t, at most floor((t+1)*budget/M) empty slots at
    the cuts 0..t.  This is what the sequential counter below enforces.  Returns (clauses, highest variable)."""
    slots = slot_table(W)
    budget = len(slots) - target * (M - F)
    require(budget >= 0, 'the slot count alone already excludes this target')
    var = len(W); prev = []; cl = []
    for j, slot in enumerate(sorted(slots)):
        mem = slots[slot]
        var += 1; hole = var                                     # hole <=> no word of this slot is chosen
        cl.append(mem + [hole]); cl += [[-hole, -x] for x in mem]
        cap = min(j + 1, (slot[0] + 1) * budget // M)            # allowed number of holes among the slots so far
        cur = list(range(var + 1, var + 1 + cap)); var += cap    # cur[i] <=> at least i+1 holes so far
        cl.append([-hole, cur[0]] if cur else [-hole])
        for i, p in enumerate(prev):
            cl.append([-p, cur[i]])
            cl.append([-p, -hole, cur[i + 1]] if i + 1 < cap else [-p, -hole])
        prev = cur
    return cl, var


def cmd_count():
    W = layer_words(); slots = slot_table(W)
    print(f'COUNT: width {M}, {F} flips: {len(W)} words, {len(slots)} slots ({len(slots) // M} per cut), every word in {M - F} of them, '
          f'at most one word per slot: at most {len(slots) // (M - F)} pairwise compatible words')


def cores_bytes():
    """The bytes of LAYER/cores.txt (unpacked from cores.txt.xz if necessary) and their SHA-256.  Only digits, spaces
    and newlines are allowed, so that this program and corecheck cannot disagree about what a line is."""
    path = os.path.join(DATA, 'cores.txt')
    if not os.path.exists(path):
        with lzma.open(path + '.xz') as src, open(path, 'wb') as dst:
            while True:
                blk = src.read(1 << 24)
                if not blk: break
                dst.write(blk)
    data = open(path, 'rb').read()
    require(set(data) <= set(b'0123456789 \n') and (not data or data.endswith(b'\n')),
            'cores.txt may contain only digits, spaces and newlines, and must end with a newline')
    return data, hashlib.sha256(data).hexdigest()


def read_cores(n):
    """Returns (list of cores, SHA-256 of cores.txt).  Every line must list at least two distinct words of the layer."""
    data, sha = cores_bytes()
    cores = [[int(x) for x in line.split(' ') if x] for line in data.decode('ascii').split('\n')[:-1]]
    require(all(len(c) >= 2 and len(set(c)) == len(c) and all(0 <= x < n for x in c) for c in cores),
            'every line of cores.txt must list at least two distinct word numbers of the layer')
    return cores, sha


# ---------------------------------------------------------------- lower bound

def read_witness(W):
    d = json.load(open(os.path.join(DATA, 'witness.json')))
    require(d['M'] == M and d['flips'] == F, 'witness.json is for another layer')
    pos = {''.join(str(bit(w, t)) for t in range(P)): i for i, w in enumerate(W)}     # the string lists w(0), w(1), ..., w(P-1)
    require(all(s in pos for s in d['words']), 'witness.json contains a string that is not a word of the layer')
    fam = [pos[s] for s in d['words']]
    require(d.get('count', len(fam)) == len(fam), 'witness.json: count does not match')
    return fam, d['direction']


def cmd_witness():
    W = layer_words(); fam, d = read_witness(W); k = len(fam)
    require(len(set(fam)) == k, 'the witness words are not distinct')
    require(len(d) == k and all(len(row) == k for row in d), 'the direction table has the wrong shape')
    pl = [plus(W[i]) for i in fam]; mi = [minus(W[i]) for i in fam]
    for x in range(k):
        for y in range(k):
            if x == y: continue
            require(isinstance(d[x][y], int) and 0 <= d[x][y] < P and (pl[x] & mi[y]) >> d[x][y] & 1, 'direction outside D(x,y)')
            require(d[y][x] == (d[x][y] + M) % P, 'd(y,x) != d(x,y)+M')
    for x in range(k):
        for y in range(k):
            for z in range(k):
                if len({x, y, z}) == 3:
                    require(on_arc(d[x][y], d[x][z], d[z][y]), 'arc condition fails')
    require(k == T - 1, f'the witness has {k} words, but the target of this layer is T = {T} (expected T-1 words)')
    print(f'LOWER BOUND VERIFIED: {k} words of the layer (M={M}, {F} flips) with a valid labelling')


def cmd_sanity():
    """The witness family and its images under the 2P rotations/reflections are labelable, so none may contain a core.
    Also: for the target len(witness) some image of the witness satisfies (a) and (b), i.e. the encoding is not vacuous."""
    W = layer_words(); pos = {w: i for i, w in enumerate(W)}; fam, _ = read_witness(W)
    full = (1 << P) - 1
    rot = lambda w, r: ((w >> r) | (w << (P - r))) & full
    rev = lambda w: int(format(w, '0%db' % P)[::-1], 2)
    images = [frozenset(pos[rot(rev(W[i]) if refl else W[i], r)] for i in fam) for refl in (0, 1) for r in range(P)]
    cores, _ = read_cores(len(W)); hit = 0
    for c in cores:
        for im in images:
            if all(x in im for x in c): hit += 1
    require(hit == 0, f'{hit} (core, image) pairs with the core inside a labelable family')
    cl, top = slot_clauses(W, len(fam)); pairs = pair_clauses(W); good = 0
    from pysat.solvers import Solver
    for im in images:
        s = Solver(name='cadical153', bootstrap_with=pairs + cl + [[(i + 1) if i in im else -(i + 1)] for i in range(len(W))])
        good += bool(s.solve()); s.delete()
    require(good > 0, 'no image of the witness satisfies the slot encoding for its own size')
    print(f'SANITY OK: none of the {len(cores)} cores lies inside any of the {len(images)} images of the witness; '
          f'{good} of the images satisfy the slot encoding for target {len(fam)}')


def cmd_cores():
    data, sha = cores_bytes()
    r = subprocess.run([os.path.join(HERE, 'corecheck'), str(M), str(F)], input=data, capture_output=True)
    out = r.stdout.decode().strip(); print(out)
    require(r.returncode == 0 and out.endswith('ALL CORES VERIFIED'), 'core check failed')
    require(f' all {data.count(10)} lines verified ' in out, 'corecheck did not see as many lines as cores.txt has')
    print(f'cores.txt sha256 {sha}')
    open(os.path.join(DATA, 'cores.ok'), 'w').write(sha + '\n')      # lets `events` say whether these very bytes were checked


# ---------------------------------------------------------------- upper bound

G = {}


def write_cnf(path, units):
    with open(path, 'w') as fh:
        fh.write(f'p cnf {G["top"]} {G["nstatic"] + len(units)}\n')
        with open(G['body']) as fb:
            while True:
                blk = fb.read(1 << 24)
                if not blk: break
                fh.write(blk)
        fh.write(''.join(f'{c[0]} 0\n' for c in units))


def event_units(i):
    order = G['order']
    return [[-(v + 1)] for v in order[:i]] + ([[order[i] + 1]] if i < len(order) else [])


def solve_with_proof(units):
    """Untrusted: returns (number of conflicts, proof as a list of text lines) or (conflicts, None) if not refuted."""
    from pysat.solvers import Solver
    s = Solver(name='cadical153', with_proof=True)
    s.append_formula(G['formula']); s.append_formula(units)
    r = s.solve(); conf = s.accum_stats()['conflicts']
    proof = s.get_proof() if r is False else None
    s.delete()
    return conf, proof


def drup_check(cnf, proof):
    """Pipes the proof to ./drup.  Returns (accepted, bytes of proof text, SHA-256 of proof text, last line of drup)."""
    pr = subprocess.Popen([os.path.join(HERE, 'drup'), cnf], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    h = hashlib.sha256(); nb = 0
    try:
        for a in range(0, len(proof), 100000):                  # the proof text: one line per lemma or deletion
            blk = ('\n'.join(proof[a:a + 100000]) + '\n').encode() if proof[a:a + 100000] else b''
            h.update(blk); nb += len(blk); pr.stdin.write(blk)
        pr.stdin.close()
    except BrokenPipeError:
        pass
    out = pr.stdout.read().decode().strip().split('\n'); rc = pr.wait()
    return rc == 0 and out[-1] == 'VERIFIED', nb, h.hexdigest(), out[-1]


def run_event(i):
    order = G['order']; units = event_units(i); w = order[i] if i < len(order) else -1
    cnf = os.path.join(G['tmp'], f'event_{os.getpid()}.cnf')
    write_cnf(cnf, units)
    t1 = time.time(); conf, proof = solve_with_proof(units); t2 = time.time()
    if proof is None:
        os.remove(cnf)
        return f'{i} {w} {conf} 0 0 - {t2 - t1:.1f} 0.0 FAIL'
    nlem = sum(1 for l in proof if not l.startswith('d'))
    ok, nb, sha, _ = drup_check(cnf, proof); t3 = time.time()
    os.remove(cnf)
    return f'{i} {w} {conf} {nlem} {nb} {sha} {t2 - t1:.1f} {t3 - t2:.1f} {"PASS" if ok else "FAIL"}'


def setup_formula():
    """Builds the formula, writes its clauses once to a temporary file, fills G.  Returns a one-line description."""
    W = layer_words(); n = len(W)
    pairs = pair_clauses(W); slots, top = slot_clauses(W, T)
    cores, cores_sha = read_cores(n)
    formula = pairs + slots + [[-(x + 1) for x in c] for c in cores]; ncores = len(cores); del cores
    order_bytes = open(os.path.join(DATA, 'order.txt'), 'rb').read()
    require(set(order_bytes) <= set(b'0123456789 \n'), 'order.txt may contain only digits, spaces and newlines')
    order = [int(x) for x in order_bytes.split()]
    require(len(set(order)) == len(order) and all(0 <= x < n for x in order), 'order.txt must list distinct words of the layer')
    tmp = tempfile.mkdtemp(prefix='verify_'); body = os.path.join(tmp, 'static.body')
    h = hashlib.sha256()
    with open(body, 'w') as fh:
        for a in range(0, len(formula), 200000):
            blk = ''.join(' '.join(map(str, c)) + ' 0\n' for c in formula[a:a + 200000])
            fh.write(blk); h.update(blk.encode())
    tag = hashlib.sha256((h.hexdigest() + ' ' + hashlib.sha256(order_bytes).hexdigest()).encode()).hexdigest()[:16]
    G.update(order=order, top=top, nstatic=len(formula), tmp=tmp, body=body, formula=formula, tag=tag, cores_sha=cores_sha)
    return (f'M={M} F={F} T={T}: {n} words, {len(pairs)} pair clauses, {len(slots)} slot clauses, {ncores} cores, '
            f'{top} variables\ncores.txt sha256 {cores_sha}\nformula sha256 {h.hexdigest()} (tag of formula and order: {tag})')


def cmd_events(workers):
    t0 = time.time(); desc = setup_formula(); order = G['order']; tag = G['tag']
    ne = len(order) + 1                                         # one event per listed word, and the final one
    word = lambda i: order[i] if i < ne - 1 else -1
    res_path = os.path.join(DATA, 'results.txt'); old = {}; ignored = 0
    if os.path.exists(res_path):                                # reuse only lines made for this very formula and order
        for line in open(res_path):
            q = line.split()
            if (len(q) == 10 and q[8] == 'PASS' and q[9] == tag and q[0].isdigit() and int(q[0]) < ne
                    and q[1] == str(word(int(q[0])))): old[int(q[0])] = q
            else: ignored += 1
    todo = [i for i in range(ne) if i not in old]
    print(f'{desc}\n{len(todo)} events to do, {len(old)} taken from earlier runs of the same formula and order'
          + (f', {ignored} other lines of results.txt ignored' if ignored else '') + f' [{time.time() - t0:.0f}s]', flush=True)
    new = {}; bad = 0
    if todo:
        try:
            with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context('fork')) as pool, open(res_path, 'a') as res:
                futures = [pool.submit(run_event, i) for i in todo]
                for k, fut in enumerate(as_completed(futures)):
                    line = fut.result(); q = line.split()
                    res.write(line + ' ' + tag + '\n'); res.flush()
                    if q[8] == 'PASS' and q[1] == str(word(int(q[0]))): new[int(q[0])] = q
                    else: bad += 1
                    print(f'  [{k + 1}/{len(todo)}, {time.time() - t0:.0f}s] event {q[0]} (word {q[1]}): {q[2]} conflicts, {q[3]} lemmas, '
                          f'{int(q[4]) / 1e6:.1f} MB proof, solve {q[6]}s, check {q[7]}s -> {q[8]}', flush=True)
        except BrokenProcessPool:
            print('FAILED: a worker process died (out of memory?). Run the same command again to resume.'); sys.exit(1)
    os.remove(G['body']); os.rmdir(G['tmp'])
    if bad or sorted(list(old) + list(new)) != list(range(ne)):
        print(f'NOT VERIFIED: {bad} events failed, {len(old) + len(new)} of {ne} passed'); sys.exit(1)
    ok_path = os.path.join(DATA, 'cores.ok')
    cores_done = os.path.exists(ok_path) and open(ok_path).read().strip() == G['cores_sha']
    print(f'UPPER BOUND VERIFIED: all {ne} refutations checked by drup ({len(new)} in this run, {len(old)} in earlier runs); '
          f'no labelable family of {T} words in this layer, '
          + ('given that this cores.txt has passed `cores`' if cores_done else f'PROVIDED that `verify.py {os.path.basename(DATA)} cores` passes for this cores.txt')
          + f' [{time.time() - t0:.0f}s]')


def main():
    if DATA is None: cmd_count(); return
    cmd = sys.argv[2]
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else max(1, (os.cpu_count() or 2) - 2)
    if cmd not in ('witness', 'cores', 'sanity', 'events', 'all'): print(__doc__); sys.exit(2)
    if cmd in ('witness', 'all'): cmd_witness()
    if cmd in ('cores', 'all'): cmd_cores()
    if cmd in ('sanity', 'all'): cmd_sanity()
    if cmd in ('events', 'all'): cmd_events(workers)


if __name__ == '__main__':
    main()
