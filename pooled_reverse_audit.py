#!/usr/bin/env python3
"""Independent exact audit of the finite arithmetic for the partial theorem."""
import json
from fractions import Fraction as Q
from pathlib import Path
import sys

S = 10**14
TARGET = Q(22955201, 20000000)
CLAIM = Q(8292902330412232619964599886492838633157,
          4179637395277254503205588800000000000000)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def floor_scaled(x):
    n, den = (S*x).as_integer_ratio()
    q, remainder = divmod(n, den)
    check(0 <= remainder < den, 'rounding direction')
    return q


def ordinary():
    # Build the t partition by halving the dyadic band [1/2,1].
    n = 192
    m = n*2**22
    t = [m] + [i*(2**k) for k in range(21, -1, -1)
               for i in range(2*n-1, n-1, -1)] + [0]
    t.reverse()
    u = [m-p for p in reversed(t)]

    def cells(grid):
        check(grid[0] == 0 and grid[-1] == m, 'ordinary coverage')
        out = []
        for p, q in zip(grid, grid[1:]):
            check(p < q, 'ordinary cell width')
            # Integrate x^3 via the fourth-power antiderivative. Store
            # each mean cube scaled by 4*m**3 for exact integer speed.
            mean, rem = divmod(q**4-p**4, q-p)
            check(rem == 0, 'inexact scaled cube mean')
            out.append((q-p, mean))
        return out

    tc, uc = cells(t), cells(u)
    check(len(tc) == len(uc) == 4225, 'ordinary size')
    v = 4*m**3
    check(min(v+x for _, x in tc) > max(y for _, y in uc), 'ordinary denominator')
    s = 0
    for width, x in tc:
        a = S*4*m*width
        b = v+x
        s += sum(a*height//(b-y) for height, y in uc)
    return Q(s, S), len(tc)*len(uc)


def reverse(spec):
    n, m, scale, rows = spec
    check((n, m, scale) == (40, 144, 10**7) and len(rows) == n, 'reverse grid')
    sa = sb = count = 0
    for i, row in enumerate(rows):
        check(isinstance(row, list) and all(type(e) is int and e >= 0 for e in row),
              'reverse parameters')
        if not row:
            continue
        t0, t1 = Q(i,n), Q(i+1,n)
        T0 = 1+t0**3
        t_integral = (t1-t0)+(t1**4-t0**4)/4
        u = [1+Q(k,m) for k in range(len(row)+1)]
        check(u[-1]**3 < T0, 'reverse cell outside region')
        cells = [(p, q, Q(e,scale)) for p,q,e in zip(u,u[1:],row)]
        thresholds = sorted([(Q(0), T0), (Q(1), Q(0))] +
                            [(1-p**3/T0, p**3) for p in u])
        check(all(p[0] < q[0] for p,q in zip(thresholds,thresholds[1:])),
              'penalty endpoint order')
        cap = Q(0)
        for z, cutoff in thresholds:
            # At these specific cutoffs no cell is partially active. Sum
            # from scratch using the integral of the active polynomial.
            penalty = Q(0)
            for p,q,r in cells:
                if p**3 >= cutoff:
                    penalty += (2*r-r*r*cutoff)*(q-p) + r*r*(q**4-p**4)/4
                else:
                    check(q**3 <= cutoff, 'partial cell at breakpoint')
            if z:
                check(penalty >= 0, 'negative penalty')
                cap = max(cap, penalty/z)
            else:
                check(penalty == 0, 'nonzero penalty at z=0')
        a, b = Q(0), -(t1-t0)*cap
        for p,q,r in cells:
            g = r*r*((q-p)*t_integral-(t1-t0)*(q**4-p**4)/4)
            check(g >= 0, 'negative integral of r^2 (T-U)')
            a += 2*r*(q-p)*(t1-t0)-g
            b += g
        sa += floor_scaled(a)
        sb += floor_scaled(b)
        count += len(row)
    return (Q(sa,S), Q(sb,S)), count


def audit_envelope(B, lines):
    # For each line, intersect the half-intervals where it dominates each
    # competitor. This does not use the incumbent's pairwise split points.
    intervals = []
    attained = set()
    stationary_count = 0
    for a,b in lines:
        lo, hi = Q(0), Q(1)
        for aa,bb in lines:
            slope = b-bb
            if slope > 0:
                lo = max(lo, (aa-a)/slope)
            elif slope < 0:
                hi = min(hi, (aa-a)/slope)
            elif a < aa:
                break
        else:
            if lo > hi:
                continue
            intervals.append((lo,hi))
            for d in {lo,hi}-{Q(1)}:
                val = B/(1-d)+a+b*d
                check(val >= CLAIM, 'deficit endpoint below claim')
                if val == CLAIM:
                    attained.add(d)
            # On a dominance interval write x=1-d, so the objective is
            # B/x + a+b - b*x. If b<0 its only stationary point is
            # x=sqrt(B/(-b)); test membership and value without rounding.
            if b < 0 and (1-hi)**2 < B/(-b) < (1-lo)**2:
                stationary_count += 1
                gap = CLAIM-a-b
                if gap >= 0:
                    sq = 4*B*(-b)
                    check(sq >= gap**2, 'deficit stationary point below claim')
                    if sq == gap**2:
                        x = gap/(2*(-b))
                        check(x*x == B/(-b), 'stationary equality')
                        attained.add(1-x)
    edge = Q(0)
    for lo, hi in sorted(intervals):
        check(lo <= edge, 'gap in dominance coverage')
        edge = max(edge, hi)
    check(edge == 1 and B > 0, 'right endpoint or singular limit')
    check(attained, 'minimum not attained')
    return len(intervals), stationary_count, sorted(attained)


def main():
    check(len(sys.argv) == 1, 'run without arguments')
    w = json.loads(Path(__file__).with_name('pooled_reverse_witness.json').read_text())
    check(Q(w['c']) == TARGET and Q(w['F']) == CLAIM, 'unexpected target or claim')
    check(len(w['witnesses']) == 7, 'not seven witness grids')
    B, count = ordinary()
    print('Ordinary B =', B, 'from', count, 'rectangles')
    lines = [(Q(0),Q(0))]
    for spec in w['witnesses']:
        (a,b), n = reverse(spec)
        lines.append((a,b))
        print('Reverse line:', a, b, 'from', n, 'cells')
    intervals, stationary, attained = audit_envelope(B, lines)
    print('Dominance intervals:', intervals, '; interior stationary points:', stationary)
    print('Minimum attained at d =', ', '.join(map(str, attained)))
    print('Exact minimum M =', CLAIM)
    margin = CLAIM*TARGET**3-3
    check(margin > 0, 'not strictly above threshold')
    print('Exact margin M*c^3 - 3 =', margin)
    print('PASS: strict partial bound', TARGET)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, ArithmeticError, OSError, KeyError, TypeError) as e:
        print('FAIL:', e, file=sys.stderr)
        sys.exit(1)
