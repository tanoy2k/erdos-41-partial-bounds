#!/usr/bin/env python3
"""Zero-argument deterministic exact finite checks; not a proof of Erdős #41."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
import sys


def need(condition, label):
    if not condition:
        raise ValueError(label)


def histogram(points, x, k):
    width = x >> k
    counts = [0] * (1 << k)
    for v in points:
        counts[(v-x)//width] += 1
    return counts, [Q(counts[i//width] * (1 << k), len(points)) for i in range(x)]


def corr(f, s):
    return sum(a*b for a, b in zip(f, f[s:])) / len(f)


def test_histograms():
    # Exhaust all nonempty subsets of the shell [8,16) and every permitted
    # depth and prefix translation for this shell. No B3 assumption here.
    x, j = 8, 3
    counts = [0, 0, 0]
    for mask in range(1, 1 << x):
        pts = [x+i for i in range(x) if mask >> i & 1]
        m = len(pts)
        hist = [histogram(pts, x, k) for k in range(j+1)]
        energy = [corr(f, 0) for _, f in hist]
        need(energy[0] == 1, 'unit energy at depth zero')
        for k, (ns, f) in enumerate(hist):
            need(sum(ns) == m and energy[k] == Q((1 << k) * sum(n*n for n in ns), m*m),
                 'histogram mass and squared energy')
            for d in range(k+1):
                g = hist[d][1]
                need(sum((a-b)**2 for a,b in zip(f,g))/x == energy[k]-energy[d] >= 0,
                     'Pythagoras')
                for s in range(((x >> d)//8)+1):
                    need(corr(g,s) >= (1-Q(s*(1 << d),x))*energy[d] >= Q(7,8)*energy[d],
                         'coarse overlap')
                    if energy[k] <= Q(17,16)*energy[d]:
                        need(corr(f,s) >= energy[d]/2 >= Q(1,2), 'fine correlation')
                        counts[0] += 1
            L = x >> k
            for s in range(x//8+1):
                H = 2*L
                frac_sum = 0
                for a,b in product(range(1 << k), repeat=2):
                    length = max(0, min((a+1)*L, (b+1)*L-s)-max(a*L,b*L-s))
                    frac_sum += Q(length * ns[a]*ns[b], L)
                    if length:
                        need(all(abs(s+y-z) < H for y in range(x+a*L,x+(a+1)*L)
                                 for z in range(x+b*L,x+(b+1)*L)), 'strict cell bridge')
                pairs = [(y,z) for y,z in product(pts,repeat=2) if abs(s+y-z)<H]
                need(Q(m*m*L,x)*corr(f,s) == frac_sum <= len(pairs), 'lattice factor')
                need(sum(y!=z for y,z in pairs) == len(pairs)-m, 'diagonal subtraction')
                counts[1] += 1
            # All sub-selections of these template points satisfy domination
            # for the per-cell upper bound. Two repeated copies model overlap.
            for sm in range(1,1 << m):
                sub = [p for i,p in enumerate(pts) if sm >> i & 1]
                nn,_ = histogram(sub,x,k)
                n = len(sub)
                cap = 2*max(ns)
                need(sum(nn) == n and max(nn) <= cap and sum(v*v for v in nn) <= cap*n,
                     'arbitrary-subset squared-mass majorant')
                counts[2] += 1
    print(f'PASS: histogram/correlation, strict lattice bridge and subset domination {tuple(counts)}')


def test_packing_and_windows():
    # Filter by exact multiset uniqueness, then test injection independently.
    total = 0
    for m in range(1, 6):
        for a in combinations(range(1, 13), m):
            sums = [sum(tr) for tr in combinations_with_replacement(a, 3)]
            if len(set(sums)) != len(sums):
                continue
            total += 1
            reduced = [s+y-z for s,y in combinations(a,2) for z in a if z not in (s,y)]
            need(len(set(reduced)) == len(reduced), 'reduced injection')
            for r in range(5):
                H = 2 << r
                need(sum(abs(z)<H for z in reduced) <= 2*H-1, 'strict window budget')
    # A nonzero diagonal arising from the proof, with nonconstant band choices.
    for a,N,D in product(range(6,9),range(1,8),range(1,6)):
        rows = [j-k for j in range(a,a+N) for k in range(D)]
        need(set(rows) == set(range(a-D+1,a+N)), 'exact row endpoints')
        for L in range(1,6):
            eps = Q(1,8*L)
            if N >= max(4*L,D-1):
                need(N//L-eps*(N+D-1)>=Q(N,2*L), 'heavy minus low-energy count')
    for eps,c,delta in product([Q(1,8),Q(1,16),Q(2,3)], [Q(1,3),Q(2)], [Q(1,4),Q(2,3)]):
        K = 32/(eps*c*delta**2)
        for d in range(13):
            # Exact ceiling of K*2^(d/3), via the monotonicity of cubing.
            target = K**3 * (1 << d)
            lo,hi = 0,1
            while hi**3 < target:
                hi *= 2
            while hi-lo > 1:
                mid = (lo+hi)//2
                if mid**3 < target:
                    lo = mid
                else:
                    hi = mid
            need((hi-1)**3 < target <= hi**3, 'band ceiling')
            need((hi*c*delta**2/16)**3 >= (2/eps)**3 * (1 << d), 'band charge')
        for D in range(1,9):
            j = 3*D+20
            m = 4 << D
            need(delta**3*(1 << j) >= m**3, 'cubic mass threshold check')
            for k in range(D):
                X,H = 1 << j, 1 << (j-k+1)
                need(H*m >= 8*X and Q(H*m*m,4*X)-m >= Q(H*m*m,8*X), 'cancellation condition')
    # Substitute a formal q for 2^(1/3): q^3=2, q>1. Spot-check the
    # geometric identity using rational q>1 and check the window cube test.
    for q,L in product([Q(5,4),Q(4,3),Q(3,2)],range(1,30)):
        delta = (q-1)/(2*q)
        need(delta*sum(q**i for i in range(L)) == (q**L-1)/(2*q) < q**(L-1)/2,
             'heavy-window geometric sum')
    for c in [Q(1,10), Q(1), Q(3)]:
        L = next(i for i in range(1,128) if c**3*(1 << (i-1))>=216)
        need(c**3*(1 << (L-1)) >= 216 and (L==1 or c**3*(1 << (L-2))<216),
             'fixed-window length threshold')
    print(f'PASS: reduced packing on {total} finite B3 sets, row endpoints, band charges, mass and frequency constants')


def test_templates():
    sizes = (5,7,11,13,17,19,23,29,31)
    intervals = 0
    for p in sizes:
        need(p > 3 and all(p % i for i in range(2,p)), 'test prime')
        x = 1 << (9*p**3-1).bit_length()
        h = x//p
        lows = [3*p*(t*t%p)+(t**3%p) for t in range(p)]
        pts = [x+t*h+low for t,low in enumerate(lows)]
        need(9*p**3 <= x < 18*p**3 and 3*max(lows) < h, 'no carries at cubic scale')
        for t,v in enumerate(pts):
            need(x+t*h <= v < x+(t+1)*h <= 2*x and abs(p*(v-x)-t*x) < x,
                 'slots and grid displacement')
        sums = set()
        for i,j,k in combinations_with_replacement(range(p),3):
            z = pts[i]+pts[j]+pts[k]
            need(z not in sums, 'template B3')
            sums.add(z)
            hi,lo = divmod(z-3*x,h)
            p2,p3 = divmod(lo,3*p)
            e1,e2,e3 = i+j+k,i*j+i*k+j*k,i*j*k
            need((hi-e1)%p == (2*e2-e1*hi+p2)%p == (3*e3-p3+e1*p2-e2*hi)%p == 0,
                 'decoding and Newton identities')
        # A subinterval containing these consecutive points has length at
        # least the diameter; it suffices to test those extremal lengths.
        for i,j in combinations_with_replacement(range(p),2):
            need((j-i+1)*x <= p*(pts[j]-pts[i])+3*x, 'interval discrepancy')
            intervals += 1
    print(f'PASS: explicit cubic templates for primes {sizes}; {intervals} extremal intervals')


def verify():
    test_histograms()
    test_packing_and_windows()
    test_templates()


if __name__ == '__main__':
    if len(sys.argv) != 1:
        sys.exit('usage: python3 verify_template_exclusion.py')
    try:
        verify()
    except Exception as exc:
        sys.exit(f'FAIL: {exc}')
    print('PASS (PARTIAL): finite exact arithmetic/combinatorics only; no Lean invocation or certification of Erdős #41.')
