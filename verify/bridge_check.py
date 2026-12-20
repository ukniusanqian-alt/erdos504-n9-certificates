#!/usr/bin/env python3
"""Exhaustive check of the two finite facts used in the passage from a TBConfig to the word model (README, "From
TBConfig to words").  For i < j < k write p = a(i,j), q = a(j,k), r = a(i,k), all in {0..M-1}, and put
d(i,j) = a(i,j), d(j,i) = a(i,j) + M (mod 2M).  Assuming the TBConfig axioms on these three values
    tb:  min(p,q) <= r <= max(p,q)          nz:  |p - q| >= 2
    war: not {p, r} = {0, M-1}              wal: not {q, r} = {0, M-1}
the script checks, for all six ways of naming the three points x, z, y:
    (NZ') d(x,z) and d(z,y) are at circular distance >= 2 in Z_2M;
    (TB') d(x,y) lies on the closed short arc between d(x,z) and d(z,y)."""
import itertools, sys

def check(M):
    L = 2 * M
    def cd(a, b):
        t = abs(a - b) % L
        return min(t, L - t)
    def on_arc(c, a, b):
        return cd(a, c) + cd(c, b) == cd(a, b)
    n = 0
    for p, q, r in itertools.product(range(M), repeat=3):
        if not (min(p, q) <= r <= max(p, q)) or abs(p - q) < 2:
            continue
        if {p, r} == {0, M - 1} or {q, r} == {0, M - 1}:
            continue
        a = {(0, 1): p, (1, 2): q, (0, 2): r}
        d = lambda u, v: a[(u, v)] if u < v else (a[(v, u)] + M) % L
        for x, z, y in itertools.permutations(range(3)):
            assert cd(d(x, z), d(z, y)) >= 2, (M, p, q, r, x, z, y)
            assert on_arc(d(x, y), d(x, z), d(z, y)), (M, p, q, r, x, z, y)
        n += 1
    return n

if __name__ == '__main__':
    for M in ([int(x) for x in sys.argv[1:]] or [3, 4, 5, 7, 9, 17]):
        print(f'M = {M}: {check(M)} admissible value triples, both statements hold in all six roles')
