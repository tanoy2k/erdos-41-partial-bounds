#!/usr/bin/env python3
"""Zero-argument deterministic finite checks for digit_normality.md (not Erdos #41)."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb
import cmath
import sys


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def convolve(a, b, q):
    out = [0] * q
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % q] += x * y
    return out


def moment_tests():
    tested = valid = three_lifts = 0
    for q in range(1, 14):
        chars = [[cmath.exp(-2j * cmath.pi * k * x / q) for x in range(q)] for k in range(q)]
        for m in range(1, q + 1):
            for B in combinations(range(q), m):
                tested += 1
                unordered = tuple(combinations_with_replacement(B, 3))
                if len({sum(U) for U in unordered}) < len(unordered):
                    continue
                valid += 1
                r = Counter(map(sum, product(B, repeat=3)))
                require(Counter(r.values()) == Counter({k: v for k, v in
                        [(1, m), (3, m * (m - 1)), (6, comb(m, 3))] if v}), (q, B, 'types'))
                E = sum(v*v for v in r.values())
                require(E == 6*m**3 - 9*m**2 + 4*m, (q, B, 'integer energy'))
                lifts = Counter(z % q for z in r)
                require(max(lifts.values()) <= 3, (q, B, 'lifts'))
                three_lifts += max(lifts.values()) == 3
                folded = [sum(r.get(x, 0) for x in range(k, 3*q-2, q)) for k in range(q)]
                a = [int(x in B) for x in range(q)]
                cyclic = convolve(convolve(a, a, q), a, q)
                require(folded == cyclic, (q, B, 'fold vs convolution'))
                # Exact root-of-unity filter: sum_k e(kv/q) is q if v=0 mod q, else 0.
                reflected = [cyclic[-k % q] for k in range(q)]
                raw_sixth = q * convolve(cyclic, reflected, q)[0]
                require(raw_sixth == q * sum(v*v for v in folded) <= 3*q*E <= 18*q*m**3,
                        (q, B, 'sixth moment'))
                numeric = sum(abs(sum(row[x] for x in B)/m)**6 for row in chars)
                require(abs(numeric - raw_sixth/m**6) < 1e-10, (q, B, 'DFT spot check'))
    require(three_lifts > 0, 'the three-lift case was not tested')
    return tested, valid, three_lifts


def freq(ks, b, js, q):
    return sum(k*b**j for k, j in zip(ks, js)) % q


def spacing(b, K):
    h = 1
    while b**h <= 2*K:
        h += 1
    return h


def frequency_tests():
    tests = vectors = 0
    for b, K, n in product(range(2, 6), range(1, 5), range(1, 9)):
        h = spacing(b, K)
        q = b**n
        for mask in range(1 << n):
            J = [j for j in range(n) if (mask >> j) & 1]
            R = [j for j in J if j <= n-h]
            require(len(J)-len(R) <= h-1, (b, K, n, J, 'trim'))
            classes = [R[i::h] for i in range(h)]
            require(max(map(len, classes))-min(map(len, classes)) <= 1, 'balance')
            for js in classes:
                if not js:
                    continue
                require(all(v-u >= h for u, v in zip(js, js[1:])), 'rank spacing')
                V = list(product(range(-K, K+1), repeat=len(js)))
                actual = {freq(ks, b, js, q) for ks in V}
                require(len(actual) == len(V), (b, K, n, js, 'alias'))
                tests += 1
                vectors += len(V)
    require(freq((-1,), 2, [2], 8) == freq((1,), 2, [2], 8), 'terminal collision control')
    require(freq((1, 0), 2, [0, 1], 8) == freq((-1, 1), 2, [0, 1], 8), 'adjacent collision control')
    return tests, vectors


def riesz_tests():
    exact = numeric = 0
    for b, K, n in [(2, 1, 6), (3, 1, 5), (2, 2, 7), (5, 2, 4), (2, 3, 7)]:
        h = spacing(b, K)
        q = b**n
        js = list(range(0, n-h+1, h))
        coeffs = []
        for j in js:
            # Signs and sizes vary by j and k; fifth powers make |c|^(6/5) rational.
            coeffs.append({k: (F(1) if k == 0 else
                           F((-1)**((abs(k)+j)%2)) * F(abs(k), 16+j)**5)
                           for k in range(-K, K+1)})
        unfolded = {0: F(1)}
        for j, col in zip(js, coeffs):
            nxt = Counter()
            for z, old in unfolded.items():
                for k, new in col.items():
                    nxt[(z+k*b**j)%q] += old*new
            unfolded = nxt
        power = {0: F(1)}
        expected = F(1)
        for j in js:
            old = power
            power = { (z+k*b**j)%q: a*(F(abs(k), 16+j)**6 if k else 1)
                      for z, a in old.items() for k in range(-K, K+1)}
            require(len(power) == (2*K+1)*len(old), 'p-norm independence')
            expected *= 1+2*sum(F(k, 16+j)**6 for k in range(1, K+1))
        require(sum(power.values()) == expected and power.keys() == unfolded.keys(), 'factorization')
        for key, value in unfolded.items():
            require(abs(value)**6 == power[key]**5, 'exact coefficient power')
            exact += 1
        for x in range(q):
            e = cmath.exp(2j*cmath.pi*x/q)
            both = 1
            for j, col in zip(js, coeffs):
                both *= sum(float(c)*e**((k*b**j)%q) for k, c in col.items())
            expr = sum(float(c)*e**k for k, c in unfolded.items())
            require(abs(both-expr) < 1e-11, 'product expansion')
            numeric += 1
    return exact, numeric


def constant_tests():
    checks = 0
    for K, a, den in product(range(1, 13), range(1, 17), range(1, 17)):
        if a > den:
            continue
        eps = F(a, den)
        t = eps**5 / (1024*(2*K)**2)
        # Raise the disputed fractional-power comparison to the fifth power.
        require((2*K)**2 * t == (eps/4)**5, 'general fractional power')
        require(t <= eps/4 <= F(1, 2), 'general log loss')
        require(t*eps - t*t - t*eps/4 >= eps*t/2 == eps**6/(2048*(2*K)**2), 'general rate')
        t0 = (eps/2)**5
        require(t0 <= eps/32 and eps*t0-t0*t0-eps*t0/2 >= eps**6/128, 'cosine rate')
        delta = rho = eps/16
        alpha = delta*rho/2
        N0 = F(1)/(alpha*rho)
        N = -(-N0.numerator//N0.denominator)
        require(N0 == 8192/eps**3 and alpha/delta+1/(2*N*alpha) <= rho, 'Fejer error')
        require(2*delta+rho <= eps/4, 'Fejer excess')
        checks += 1
    for h, den, a, L in product(range(1, 7), range(1, 8), range(1, 8), range(145)):
        if a > den:
            continue
        eps = F(a, den)
        if L >= 4*h/eps:
            for removed in range(h):
                require(eps*L-removed >= eps*L/2, 'trimmed sum')
                require((L-removed)//h >= F(L, 2*h), 'balanced long class')
    # Check the half-open digit cylinder, including terminating expansions and grid endpoints.
    digits_checked = 0
    for b in range(2, 6):
        for n in range(1, 6):
            q = b**n
            for x in range(q):
                ds = [(x//b**(n-i))%b for i in range(1, n+1)]
                for j in range(n):
                    for r in range(1, n-j+1):
                        v = 0
                        for d in ds[j:j+r]:
                            v = b*v+d
                        y = F((b**j*x)%q, q)
                        require(F(v,b**r) <= y < F(v+1,b**r), 'word boundary convention')
                        digits_checked += 1
    return checks, digits_checked


def main():
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 verify_digit_normality.py')
    total, valid, three = moment_tests()
    print(f'PASS: every nonempty subset for q=1..13 ({total} subsets, {valid} B3 sets; {three} cases with three lifts)')
    tests, vectors = frequency_tests()
    print(f'PASS: {tests} separated families, {vectors} explicit frequency vectors, two aliasing controls')
    exact, numeric = riesz_tests()
    print(f'PASS: {exact} exact rational power/coefficient checks and {numeric} numerical Riesz evaluations')
    checks, boundaries = constant_tests()
    print(f'PASS: {checks} rational parameter cases, balanced trim and {boundaries} exact digit-cylinder checks')
    print('PARTIAL: finite independent checks only; analytic proof in digit_normality.md; Erdős #41 not settled.')


if __name__ == '__main__':
    main()
