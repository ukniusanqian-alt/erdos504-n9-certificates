#!/usr/bin/env python3
"""Negative tests for the two checkers.

    python3 tamper.py [LAYER] [event]        default: layer3, event 0 (half a minute)

1. corecheck: 300 random subfamilies of the witness family (3 to 12 words, all labelable) are offered as "cores".
   Every one of them must be rejected.
2. drup: the proof of one event is regenerated and replayed against
     (a) the right formula                                   -> must be accepted;
     (b) the formula without the core clauses;
     (c) the formula for the target T-1 instead of T (with the cores);
     (d) the right formula, but only the first half of the proof  -> must be rejected (no empty clause).
   For (b) and (c) the solver is asked whether the damaged formula is satisfiable.  If it is, a sound checker has to
   reject every proof, and the script insists on that.  If it is not, a rejection is likely but not logically forced;
   the outcome is only reported.
"""
import sys, os, random, subprocess, tempfile

layer = sys.argv[1] if len(sys.argv) > 1 else 'layer3'
ev = int(sys.argv[2]) if len(sys.argv) > 2 else 0
sys.argv = ['verify.py', os.path.join(os.path.dirname(os.path.abspath(__file__)), layer) if not os.path.isdir(layer) else layer, 'events']
import verify as V


def write(path, clauses):
    top = max(abs(l) for c in clauses for l in c)
    with open(path, 'w') as fh:
        fh.write(f'p cnf {top} {len(clauses)}\n')
        for a in range(0, len(clauses), 200000):
            fh.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses[a:a + 200000]))


def satisfiable(clauses):
    from pysat.solvers import Solver
    s = Solver(name='cadical153'); s.append_formula(clauses); r = s.solve(); s.delete()
    return r


def main():
    rng = random.Random(1); W = V.layer_words(); n = len(W)
    fam, _ = V.read_witness(W); N = 300; rej = 0
    for _ in range(N):
        sub = rng.sample(fam, rng.randint(3, min(12, len(fam))))
        r = subprocess.run([os.path.join(V.HERE, 'corecheck'), str(V.M), str(V.F)],
                           input=(' '.join(map(str, sub)) + '\n').encode(), capture_output=True)
        rej += r.returncode != 0 and r.stdout.decode().strip().endswith('FAILED')
    print(f'corecheck: {rej} of {N} labelable subfamilies of the witness rejected', flush=True)
    assert rej == N

    V.setup_formula(); units = V.event_units(ev); tmp = V.G['tmp']
    pairs = V.pair_clauses(W); slots, _ = V.slot_clauses(W, V.T); slots1, _ = V.slot_clauses(W, V.T - 1)
    cores = V.G['formula'][len(pairs) + len(slots):]
    conf, proof = V.solve_with_proof(units)
    assert proof is not None, 'the solver did not refute this event'
    print(f'event {ev}: {conf} conflicts, {len(proof)} proof lines', flush=True)
    cnf = os.path.join(tmp, 't.cnf'); failed = 0

    write(cnf, pairs + slots + cores + units)
    ok = V.drup_check(cnf, proof)[0]
    print(f'(a) right formula, full proof: {"accepted" if ok else "REJECTED (wrong!)"}', flush=True); failed += not ok

    for name, damaged in (('(b) formula without the cores', pairs + slots + units),
                          (f'(c) formula for target {V.T - 1}', pairs + slots1 + cores + units)):
        sat = satisfiable(damaged); write(cnf, damaged)
        ok = V.drup_check(cnf, proof)[0]
        note = 'the damaged formula is satisfiable, so rejection is mandatory' if sat else 'the damaged formula is still unsatisfiable, rejection not forced'
        print(f'{name}: {"ACCEPTED" if ok else "rejected"} ({note})', flush=True)
        failed += bool(ok and sat)

    write(cnf, pairs + slots + cores + units)
    ok, _, _, last = V.drup_check(cnf, proof[:len(proof) // 2])
    print(f'(d) right formula, first half of the proof: {"ACCEPTED (wrong!)" if ok else "rejected"}', flush=True); failed += bool(ok)

    os.remove(cnf); os.remove(V.G['body']); os.rmdir(tmp)
    print('TAMPER TESTS PASSED' if not failed else f'TAMPER TESTS FAILED ({failed})')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
