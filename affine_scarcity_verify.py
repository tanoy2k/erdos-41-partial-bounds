#!/usr/bin/env python3
"""Exact checks of rational constants and the finite counting certificates.

The universal proofs and the limiting arguments are in affine_scarcity.md.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import sys


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def constants():
    h = F(1, 16)
    lo, mid, hi = F(17, 16), F(13, 8), F(31, 16)
    smax, kappa = F(1, 4), F(1, 8)
    s, y, x = F(5, 16), F(35, 64), F(7, 4)
    require(1 < lo < mid < hi < 2, 'placement')
    require(mid+smax+h == hi and smax < lo, 'placement and orientation')
    require(18+6 == 24 and F(24, 768) == F(1, 32), 'small-prefix bound')
    require((2*s)**3 <= smax and F(1, 32)*8 == smax, 's bound')
    require(mid-lo-2*kappa*h == y and 2-2*kappa == x, 'local counts')
    require(s*y*x == F(1225, 4096) >= F(1, 4), 'product count')
    require(2/F(1, 4) == 8 and 2**4*h == 1, 'packing and j0')


def is_b3(seq):
    sums = [sum(t) for t in combinations_with_replacement(seq, 3)]
    return len(sums) == len(set(sums))


def finite_certificates():
    # Equality of the two multisets forgets only ordering, not multiplicity.
    # At most six named entries occur; first-occurrence labels give every
    # equality pattern, independent of the number or sizes of the integers.
    def patterns(prefix=()):
        if len(prefix) == 6:
            yield prefix
        else:
            for a in range(max(prefix, default=-1)+2):
                yield from patterns(prefix+(a,))
    n = 0
    for s,y,x,S,Y,X in patterns():
        n += 1
        if s == y or S == Y or x in (s,y) or X in (S,Y):
            continue
        if Counter((s,y,X)) == Counter((S,Y,x)):
            require(x == X and {s,y} == {S,Y}, 'signed multiset cancellation')
    require(n == 203, 'all equality patterns on six names')
    # Exhaust all small sets as an independent check of the B3 implication.
    count = 0
    for mask in range(1 << 10):
        seq = [k for k in range(1, 11) if mask & (1 << (k-1))]
        if not is_b3(seq):
            continue
        count += 1
        values = [s+y-x for s,y in combinations(seq,2) for x in seq if x not in (s,y)]
        require(len(set(values)) == len(values), 'B3 signed injection')
    # Exact half-open lattice output and count-function conventions.
    seq = set(range(1,41)) - {7, 13, 28}
    points = [F(i,6) for i in range(61)]
    for u,v in combinations(points,2):
        require(sum(u<a<=v for a in seq) == sum(a<=v for a in seq)-sum(a<=u for a in seq), 'half-open count')
    for H in range(1,17):
        require(len(range(-H,H)) == 2*H, 'signed output capacity')
        for sy in range(1,21):
            require({sy-x for x in range(sy-H+1,sy+H+1)} == set(range(-H,H)), 'output direction')
    return count


def main():
    if len(sys.argv) != 1:
        raise SystemExit('This verifier takes zero arguments.')
    constants()
    print(f'Affine scarcity checks passed; {finite_certificates()} small B3 sets checked.')


if __name__ == '__main__':
    main()
