#!/usr/bin/env python3
"""Negative tests: corrupt certificates in several ways and confirm that the checkers reject them.
    python3 verify/tamper_test.py [--data data]
"""
import argparse, json, os, random, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cross as J, branch_b as B


def leaves(t, out):
    if t[0] in ('L', 'cover'):
        out.append(t)
    else:
        leaves(t[2], out)
        leaves(t[3], out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--data', default=os.path.join(os.path.dirname(HERE), 'data'))
    args = ap.parse_args()
    rnd = random.Random(7)
    B.KN = set()
    B.PRIOR = {}
    tmp = os.path.join(tempfile.mkdtemp(), 'tampered.json')

    def run(obj, seven, step):
        json.dump(obj, open(tmp, 'w'))
        try:
            B.check_tree((tmp, seven, step))
            return 'accepted'
        except AssertionError as e:
            return 'rejected (' + str(e.args[0][0] if e.args and isinstance(e.args[0], tuple) else 'assertion') + ')'

    ok = True
    d5 = os.path.join(args.data, 'branchB', 'phase5')
    for name in sorted(os.listdir(d5))[:3]:
        a, gone, tree = json.load(open(os.path.join(d5, name)))
        live = sorted(set(range(J.n5)) - set(gone))
        t2 = json.loads(json.dumps(tree))
        ls = []
        leaves(t2, ls)
        for lf in ls:
            for row in lf[1]:
                row[0] = max(1, row[0] // 2)
        t3 = json.loads(json.dumps(tree))
        ls = []
        leaves(t3, ls)
        for lf in ls:
            row = lf[1][0]
            row.append(rnd.choice([v for v in live if v not in row[1:]]))
        tests = [
            ('unchanged', [a, gone, tree], 'accepted'),
            ('three initial removals dropped', [a, gone[3:], tree], 'rejected'),
            ('forty unjustified removals added', [a, gone + rnd.sample(live, 40), tree], 'rejected'),
            ('all weights halved', [a, gone, t2], 'rejected'),
            ('a random word added to the first row of every leaf', [a, gone, t3], 'rejected'),
        ]
        for label, obj, want in tests:
            got = run(obj, False, 0)
            good = got.startswith(want)
            ok &= good
            print(f'{name}: {label}: {got}{"" if good else "   <-- UNEXPECTED"}')
    dg = os.path.join(args.data, 'branchB', 'graphs')
    rej = 0
    names = sorted(os.listdir(dg))[:60]
    for i, name in enumerate(names, 1):
        rej += run(json.load(open(os.path.join(dg, name))), True, i).startswith('rejected')
    print(f'seven-layer trees without any previously proved forbidden set: {rej} of {len(names)} rejected')
    ok &= rej == len(names)
    os.remove(tmp)
    print('TAMPER TESTS BEHAVE AS EXPECTED' if ok else 'UNEXPECTED RESULT')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
