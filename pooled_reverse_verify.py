#!/usr/bin/env python3
"""Exact numerical certificate for the partial theorem in pooled_reverse.md."""
import json
from fractions import Fraction as Q
from pathlib import Path
import sys

S = 10**14


def require(test, message):
    if not test:
        raise ValueError(message)


def down(x):
    return x.numerator * S // x.denominator


def mean3_num(a, b):
    # Four times the mean cube, in common-denominator integer coordinates.
    return (a + b) * (a*a + b*b)


def ordinary(n=192, levels=23):
    m = n << (levels - 1)
    grid = [0] + [i << k for k in range(levels - 1)
                  for i in range(n, 2*n)] + [m]
    require(grid[0] == 0 and grid[-1] == m, 'ordinary endpoints')
    require(all(a < b for a, b in zip(grid, grid[1:])), 'ordinary grid')
    data = [(b-a, mean3_num(a,b), mean3_num(m-b,m-a))
            for a, b in zip(grid, grid[1:])]
    v = 4*m**3
    factor = S*4*m
    return Q(sum((factor*dt)*du // (v+T-U)
                 for dt,T,_ in data for du,_,U in data), S)


def positive_integer(x):
    return type(x) is int and x > 0


def reverse(spec):
    n, m, scale, rows = spec
    require(all(map(positive_integer, (n,m,scale))), 'grid denominators')
    require(len(rows) == n, 'number of t cells')
    alpha = beta = 0
    for i, row in enumerate(rows):
        require(isinstance(row, list), 'u cells')
        T0 = 1 + Q(i,n)**3
        Tavg = 1 + Q(mean3_num(i,i+1), 4*n**3)
        if not row:
            continue
        # Row lists consecutive u cells starting at u=1 (its open endpoint).
        require(Q(m+len(row), m)**3 < T0, 'u cell outside reverse region')
        require(all(type(x) is int and x >= 0 for x in row), 'nonnegative r')
        A = H = K = 0
        # Suffix integrals of 2r, r², and r²*u³ have denominators
        # m*scale, m*scale², and 4*m⁴*scale², respectively.
        AD = m*scale
        HD = m*scale**2
        KD = 4*m**3*HD
        M = Q(0)
        for k in range(len(row)-1, -1, -1):
            r = row[k]
            A += 2*r
            H += r*r
            K += r*r*mean3_num(m+k,m+k+1)
            U = Q(m+k,m)**3
            value = Q(A,AD) + Q(K,KD) - U*Q(H,HD)
            M = max(M, value/(1-U/T0))
        # z=1, at which every u cell is active.  At the highest-u threshold
        # and at z=0 the integral is zero and no division is necessary.
        M = max(M, Q(A,AD)+Q(K,KD))
        G = Tavg*Q(H,HD)-Q(K,KD)
        alpha += down((Q(A,AD)-G)/n)
        beta += down((G-M)/n)
    return Q(alpha,S), Q(beta,S)


def quadratic_min(A, B, C, lo, hi):
    def f(x):
        return (A*x+B)*x+C
    out = min(f(lo),f(hi))
    if A > 0:
        v = -B/(2*A)
        if lo < v < hi:
            out = min(out,f(v))
    return out


def covers(B, lines, F):
    # Include every pairwise line intersection strictly inside [0,1].
    points = {Q(0), Q(1)}
    for i, (alpha, beta) in enumerate(lines):
        for a, b in lines[:i]:
            if beta != b:
                d = (a-alpha)/(beta-b)
                if 0 < d < 1:
                    points.add(d)
    points = sorted(points)
    # A midpoint maximizer stays a maximizer on the whole closed piece.
    # Multiplying by 1-d gives a quadratic, checked on that whole piece.
    for lo, hi in zip(points, points[1:]):
        mid = (lo+hi)/2
        alpha, beta = max(lines, key=lambda ab: ab[0] + ab[1]*mid)
        require(quadratic_min(-beta, beta-alpha+F, B+alpha-F, lo, hi) >= 0,
                'uncovered deficit interval ['+str(lo)+', '+str(hi)+']')
    # Optional for a lower bound, but required here to certify sharpness
    # for this particular rounded envelope and ordinary lower sum.
    for d in points[:-1]:
        if B/(1-d) + max(a+b*d for a,b in lines) == F:
            return len(points)-1, d
    raise ValueError('claimed envelope minimum not attained at a breakpoint')


def verify():
    data = json.loads(Path(__file__).with_name('pooled_reverse_witness.json').read_text())
    c, F = Q(data['c']), Q(data['F'])
    B = ordinary()
    require(B > 0 and F*c**3 > 3 and 0 < c < Q(117,100), 'final strict inequality')
    lines = [(Q(0), Q(0))] + [reverse(spec) for spec in data['witnesses']]
    require(len(lines) > 1, 'missing witness')
    pieces, d_min = covers(B, lines, F)
    print('Ordinary B >=', B)
    print('Pooled (alpha, beta) >= componentwise:')
    for alpha,beta in lines[1:]:
        print(' ', alpha, beta)
    print('Certified deficit intervals:', pieces)
    print('Envelope minimum attained at d =', d_min)
    print('Certified combined coefficient F =', F)
    print('PASS: liminf <', c, '(F*c^3 > 3)')


if __name__ == '__main__':
    try:
        require(len(sys.argv) == 1, 'run without arguments')
        verify()
    except (ArithmeticError, ValueError, OSError, KeyError, TypeError, IndexError) as exc:
        print('FAIL:', exc, file=sys.stderr)
        sys.exit(1)
    sys.exit(0)
