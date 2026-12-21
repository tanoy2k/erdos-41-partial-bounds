#!/usr/bin/env python3
"""Exact finite regression checks for rank_law.md, not an infinite proof."""

import sys
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def is_b3(points):
    sums = [sum(p) for p in combinations_with_replacement(points, 3)]
    return len(set(sums)) == len(sums)


def ordered_triples(points):
    return [(s, y, x) for s, y in combinations(points, 2)
            for x in points if x != s and x != y]


def signed(p):
    s, y, x = p
    return s + y - x


def check_lattice():
    count = 0
    fixtures = (a for n in range(1, 8) for a in combinations(range(1, 12), n))
    for a in fixtures:
        if not is_b3(a):
            continue
        count += 1
        for i in range(len(a)):
            for j in range(i, len(a)):
                require((j - i + 1)**3 <= 18*(a[j] - a[i]) + 6,
                        'interval count')
        outputs = [signed(p) for p in ordered_triples(a)]
        require(len(outputs) == len(set(outputs)), 'reduced signed injectivity')
    require(count > 100, 'insufficient small B3 fixtures')

    # The base-4 digits of triple sums are multiplicities (no carries).
    a = tuple(4**i for i in range(8))
    require(is_b3(a), 'wide fixture B3')
    shell_indices = tuple(range(15))
    totals = []
    for j in shell_indices:
        lo, hi = 2**j, 2**(j+1)
        totals.append([signed(p) for p in ordered_triples(a)
                       if lo <= max(p) < hi])
    require(sum(map(len, totals)) == len(ordered_triples(a)), 'disjoint shell coverage')
    widths = (0, 1, 4, 16, 63, 1000, 4**8)
    for width in widths:
        output = [z for row in totals for z in row if abs(z) <= width]
        # Nonnegative integer weights, on positive and negative outputs.
        def w(z):
            return 1 + (z*z+7*z) % 19
        require(len(output) == len(set(output)), 'shared shell outputs')
        require(len(output) <= 2*width + 1, 'finite packing width')
        require(sum(map(w, output)) <= sum(w(z) for z in range(-width, width+1)),
                'weighted pooled packing')
    return count


def check_rank_cells():
    values = (0, 1, 4, 16, 64, 256, 1024)
    scales = tuple(Q(p, q) for p in range(1, 6) for q in range(1, 5))
    for r, R in product(scales, repeat=2):
        for n in range(len(values)):
            left = Q(n, 1)/(r*R)
            right = Q(n+1, 1)/(r*R)
            require(right-left == 1/(r*R), 'rank-cell mass')
            for t in (left, (left+right)/2, (left+2*right)/3):
                u = r*R*t
                i = u.numerator // u.denominator
                require(i == n, 'rank-cell indexing')
                require(r**(-3)*(values[i]/R**3) == values[n]/(r*R)**3,
                        'rank profile scaling')
            require((right-left)*r == 1/R, 'transformed atom weight')
    # Cell normalization error from the analytic comparison.  The midpoint
    # quadrature bounds below check the elementary log-weight inequalities
    # WITHOUT approximating the logarithm: each uses an exact rational bound.
    for n in range(1, 200):
        for a in (1, n**3, 4*n**3):
            C = Q(4)
            b = Q(a, n**3)
            for r in (Q(n), Q(2*n+1, 2), Q(n+1)):
                require(0 <= b - a/r**3 <= 3*C/n, 'normalized cell values')
        for k in range(31):
            x = Q(k, 30*n)
            require(1-x <= 1/(1+x) <= 1, 'log weight integrand bounds')


def check_shell_scaling_and_energy():
    rho = tuple((Q(v, 24), Q(k, 15))
                for k, v in enumerate((1, 5, 9, 25, 30, 45, 59, 81, 151), 1))
    for r in (Q(1, 2), Q(3, 4), Q(1), Q(3, 2), Q(2), Q(3)):
        d = r**3
        transformed = tuple((x/d, w/r) for x, w in rho)
        for h in (Q(1, 23), Q(1, 4), Q(1), Q(3, 2)):
            def mass(data, lo, hi, gap):
                return sum((ws*wy*wx for ((s, ws), (y, wy), (x, wx))
                            in product(data, repeat=3)
                            if s < y and lo <= max(s, y, x) < hi
                            and abs(s+y-x) <= gap), Q(0))
            require(mass(rho, d, 2*d, h) == d*mass(transformed, 1, 2, h/d),
                    'exact shell mass scaling')
    # Arbitrary rational separation distribution at widths 2^{-j}.
    gaps = [(Q(k, 128), Q(1+k % 9, 11)) for k in range(1, 141)]
    J = 7
    widths = [Q(1, 2**j) for j in range(J+1)]
    q = [sum(w for x, w in gaps if x <= h)/h for h in widths]
    ground = sum(w/x for x, w in gaps)
    far = sum(w for x, w in gaps if x > 1)
    require(ground <= far + 2*sum(q), 'dyadic energy majorant')
    for h in widths:
        for x, _ in gaps:
            if h/2 < x <= h:
                require(1/x <= 2/h, 'pointwise dyadic reciprocal bound')


def downcross(a, b, level, closed_left=True):
    return int((b <= level if closed_left else b < level) and level < a)


def check_crossings():
    values = [Q(k, 4) for k in range(-9, 10)]
    for a, b, c, z in product(values, repeat=4):
        require(downcross(a, c, z) <= downcross(a, b, z)+downcross(b, c, z),
                'midpoint refinement')
    # A rational synthetic log path g=H-3u, with H nondecreasing, taking
    # both increasing and decreasing steps and revisiting some values.
    n = 64
    h = [Q(0)]
    for i in range(1, n+1):
        h.append(h[-1] + (Q(9, 32) if i % 6 == 0 else Q(0)))
    g = [h[i] - Q(3*i, n) for i in range(n+1)]
    levels = sorted(set(g))
    require(len(levels) > 2, 'nontrivial span fixture')
    mids = [(a+b)/2 for a, b in zip(levels, levels[1:])]
    for j in range(7):
        stride = 2**(6-j)
        pairs = [(g[i], g[i+stride]) for i in range(0, n, stride)]
        require(all(max(a-b, 0) <= Q(3*stride, n) for a, b in pairs),
                'one-sided drop bound')
        for z in mids:
            require(sum(downcross(a, b, z) for a, b in pairs) ==
                    sum(downcross(a, b, z, False) for a, b in pairs),
                    'open spans agree off sampled endpoints')
        # Integrate the step count against 1+z^2 in two exact ways.
        def primitive(x):
            return x + x**3/3
        lhs = sum((primitive(a)-primitive(b) for a, b in pairs if b < a), Q(0))
        rhs = sum(((primitive(v)-primitive(u))*sum(downcross(a, b, z) for a, b in pairs)
                   for u, v, z in zip(levels, levels[1:], mids)), Q(0))
        require(lhs == rhs, 'finite integrated crossing identity')


def main():
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 rank_law_verify.py (no arguments)')
    count = check_lattice()
    check_rank_cells()
    check_shell_scaling_and_energy()
    check_crossings()
    print(f'PASS: {count} small B3 sets; exact rank cells, pooled shells, dyadic energy, and crossings.')
    print('Finite checks only; the infinite analytic proof is in rank_law.md.')


if __name__ == '__main__':
    main()
