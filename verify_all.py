#!/usr/bin/env python3
"""Standalone, zero-dependency, dual-checker + Lean-literal bridge + tamper-control verifier
for Erdős Problem #41 (`liminf |A ∩ [1,N]| / N^(1/3) < 2269/2000 = 1.1345`).

Note on proof architecture:
  The mathematical theorem `Erdos41Cert606.erdos_41_liminf_lt` (and `Erdos41Audit.erdos_41_liminf_lt_2269_div_2000`)
  is proved 100% inside the Lean 4 kernel (`src/*.lean`, 375 modules, `0 sorry`, `0 native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only) and does NOT trust Python or JSON.

  This script provides fast, zero-arg, pure Python 3 stdlib (`int` / `fractions.Fraction`) auditing:
    1. Checker A (`check_primal_strip_predicate`): exact integer replay of Lean Boolean predicates
       `chkB`, `chkS`, `chkF`, `Adm` four-way caps, diagonal & `Pn` bounds, and strict `F * Q^3 > 3`.
    2. Checker B (`check_independent_rational_dual`): independent `Fraction`-arithmetic verification
       of the pooled strip functional `Val(f) >= F * (1 + lambda)` across `[0, 1]`.
    3. Lean Source & Literal Bridge Audit (`check_lean_literal_bridge_and_hygiene`): verifies that all
       375 `.lean` files contain zero escape hatches (`sorry`, `admit`, `axiom`, `native_decide`, etc.)
       and that every Lean literal across `Erdos41Cert606Base`, `Erdos41Cert606S0..S43`, and all 264
       row-chunk modules `Erdos41Cert606S<j>C<c>` matches `witness_606.json` bit-for-bit.
    4. Mandatory Tamper Controls (`run_tamper_controls`): mutates 4 distinct components of an in-memory
       copy of `witness_606.json` and verifies that BOTH Checker A and Checker B strictly reject each tamper.
"""
from __future__ import annotations

import copy
import json
import pathlib
import re
import sys
import time
from fractions import Fraction as Fr

T = 10**13
N_TOTAL = 10**7
D_RANKS = N_TOTAL * T
KX = 10**8
KS = 10**6
PD = (D_RANKS + 1) * (D_RANKS + 2) * (D_RANKS + 3)


def q4(k: int) -> int:
    return k * (k + 1) * (k + 2) * (k + 3)


def check_primal_strip_predicate(W: dict, quiet: bool = False) -> tuple[bool, str]:
    """Checker A: exact integer/Boolean mirror of `Erdos41StripDefs` (`chkB`, `chkS`, `chkF`) + `strip_liminf`."""
    try:
        LN, LD = W["lam"]
        UN = W["un"]
        B = W["B"]
        st = W["strips"]
        tn = W["tn"]
        F = Fr(*W["F"])
        Q = Fr(*W["Q"])
    except Exception as exc:
        return False, f"malformed witness header: {exc}"

    flat = [LN, LD, UN, tn] + [z for b in B for z in b] + [z for s in st for z in s[:3] + s[3]]
    if not (all(type(z) is int and z >= 0 for z in flat) and LD > 0 and UN > 0):
        return False, "V0 failed: non-natural or non-positive scale parameter"

    lam = Fr(LN, LD)
    u = Fr(UN, 10**6)
    if not (lam * (1 + 2 * u) <= u * u):
        return False, "V1 failed: lam*(1+2u) <= u^2 violated"

    s = 0
    for idx, row in enumerate(B):
        if len(row) != 5:
            return False, f"V2 failed: block {idx} length != 5"
        w, X, g, ml, mh = row
        if w <= 0:
            return False, f"V2 failed: block {idx} non-positive width"
        if not (((s + w) * 10**5 + 10**7) ** 3 * KX <= X * (10**12) ** 3):
            return False, f"V2 failed: cube cap violated at block {idx}"
        lo_m = q4(s * T) * 10**6 + 4 * ml * T * PD
        mid_m = q4((s + w) * T) * 10**6
        hi_m = q4(s * T) * 10**6 + 4 * mh * T * PD
        if not (lo_m <= mid_m <= hi_m):
            return False, f"V2 failed: block mass [ml, mh] violated at block {idx}"
        if not (g <= 10**40):
            return False, f"V2 failed: price bound exceeded at block {idx}"
        s += w
    if s != N_TOTAL:
        return False, f"V2 failed: block widths sum to {s} != {N_TOTAL}"

    if not st or st[0][1] != 0 or st[-1][2] != KX or not all(a[2] == b[1] for a, b in zip(st, st[1:])):
        return False, "V3 failed: strips do not partition [0, 10^8]"

    n = len(B)
    w_vec = [b[0] for b in B]
    X_vec = [b[1] for b in B]
    S3 = sum(b[2] * b[3] for b in B)
    worst_t = None

    for j, (y, lo, hi, x) in enumerate(st):
        if len(x) != n or lo > hi:
            return False, f"C7 failed at strip {j}"
        A = [[10**14 // max(y + x[p] - x[q], 200000) for q in range(n)] for p in range(n)]
        S1 = S2 = S4 = 0
        for p in range(n):
            r1 = r2 = pos = neg = 0
            Xp = X_vec[p]
            xp = x[p]
            for q in range(n):
                Xq = X_vec[q]
                Wm = max(min(Xp, Xq, max(Xp + Xq - lo, 0), hi), 1)
                v = min(10**14 // max(y - xp - x[q], 1), 10**9, 10**20 // (UN * Wm))
                a_pq = A[p][q]
                if not (0 <= a_pq <= 500 * KS):
                    return False, f"C8 failed at strip {j} ({p},{q})"
                if not (0 <= v <= 1000 * KS and v * UN * min(Xp, Xq, max(Xp + Xq - lo, 0), hi) <= 10**20):
                    return False, f"C9 failed: Adm four-way cap violated at strip {j} ({p},{q})"
                wq = w_vec[q]
                r1 += wq * (2 * LD * a_pq + LN * v)
                r2 += wq * (2 * LD * a_pq * a_pq + LN * v * v)
                pos += wq * LD * a_pq * a_pq
                neg += wq * (LN * v * v + LD * A[q][p] ** 2)
            S1 += w_vec[p] * r1
            S2 += w_vec[p] * r2
            S4 += max(B[p][2] + pos - neg, 0) * B[p][4]
        for z in (lo, hi):
            num = 2 * KS * 10**6 * KX * S1 + 2 * z * S3 - z * 10**6 * S2 - 2 * KX * S4
            den = 2 * 10**14 * LD * KS * KS * KX
            t_val = num // den
            if t_val < tn:
                return False, f"V4 failed at strip {j}, z={z}: certified {t_val} < tn={tn}"
            if worst_t is None or t_val < worst_t[0]:
                worst_t = (t_val, j, z)

    H = 1000
    dl = Fr(1, 10**5)
    Pn = Fr(2 * H + H * H) / (4 * dl * dl * (D_RANKS + 2))
    diag = Fr(D_RANKS, D_RANKS * (D_RANKS - 1)) * (2 * 500 + lam * H + lam * H * H)
    if not (F * (1 + lam) <= Fr(tn, 10**6) - diag - lam * Pn):
        return False, "V5 failed: diagonal + lam*Pn error bound exceeded"
    if not (F * (1 + lam) + Fr(1, 10**5) <= Fr(tn, 10**6)):
        return False, "V5b failed: Lean 10^-5 slack inequality violated"
    if not (F * (Q**3) > 3):
        return False, f"V6 failed: F*Q^3 = {F * (Q**3)} <= 3"

    if not quiet:
        print(f"  [Checker A] PASS: {n} blocks x {len(st)} strips, worst_tn={worst_t[0]} >= {tn}, F={F}, Q={Q} ({float(Q):.6f})")
    return True, "OK"


def check_independent_rational_dual(W: dict, quiet: bool = False) -> tuple[bool, str]:
    """Checker B: independent exact rational (`Fraction`) verification of the affine strip lower bound
    `Val(f) >= F*(1+lam)` at every strip endpoint `f in {lo/10^8, hi/10^8}` + global coverage & threshold."""
    try:
        LN, LD = W["lam"]
        UN = W["un"]
        B = W["B"]
        st = W["strips"]
        tn = W["tn"]
        F = Fr(*W["F"])
        Q = Fr(*W["Q"])
    except Exception as exc:
        return False, f"invalid payload: {exc}"

    if LD <= 0 or UN <= 0 or len(B) == 0 or len(st) == 0:
        return False, "degenerate parameters"

    lam = Fr(LN, LD)
    u = Fr(UN, 10**6)
    if lam <= 0 or u <= 0 or lam * (1 + 2 * u) > u * u:
        return False, "reverse cap parameter condition failed"

    # Independently check rank partition & telescoping telescoping fourth-degree polynomial identity
    cum_w = 0
    for w, X, g, ml, mh in B:
        if any(type(v) is not int or v < 0 for v in (w, X, g, ml, mh)) or w == 0 or g > 10**40:
            return False, "invalid block entry"
        pi_hi = Fr((cum_w + w) * T, D_RANKS) + Fr(1, 10**5)
        if pi_hi**3 > Fr(X, KX):
            return False, "independent rational cube cap check failed"
        exact_mass_diff = Fr(q4((cum_w + w) * T) - q4(cum_w * T), 4 * PD)
        if not (Fr(ml * T, 10**6) <= exact_mass_diff <= Fr(mh * T, 10**6)):
            return False, "independent rational block mass check failed"
        cum_w += w
    if cum_w != N_TOTAL:
        return False, "rank blocks do not sum to N_TOTAL"

    if st[0][1] != 0 or st[-1][2] != KX:
        return False, "strip interval does not start at 0 and end at 1"
    for idx in range(len(st) - 1):
        if st[idx][2] != st[idx + 1][1]:
            return False, f"strip gap/overlap between {idx} and {idx + 1}"

    n = len(B)
    w_vec = [b[0] for b in B]
    X_vec = [b[1] for b in B]
    g_real_scaled = [b[2] for b in B]
    ml_vec = [b[3] for b in B]
    mh_vec = [b[4] for b in B]
    credit_S3 = sum(g_real_scaled[p] * ml_vec[p] for p in range(n))

    min_margin = None
    target_row = Fr(tn, 10**6)

    for j, (y, lo, hi, x) in enumerate(st):
        if len(x) != n or lo > hi or any(type(v) is not int or v < 0 for v in [y, lo, hi] + list(x)):
            return False, f"invalid strip {j}"
        A_mat = [[10**14 // max(y + x[p] - x[q], 200000) for q in range(n)] for p in range(n)]
        lin_sum = 0
        quad_sum = 0
        hinge_sum = 0
        for p in range(n):
            wp = w_vec[p]
            Xp = X_vec[p]
            xp = x[p]
            mismatch_num = g_real_scaled[p]
            for q in range(n):
                wq = w_vec[q]
                Xq = X_vec[q]
                cap_denom = min(Xp, Xq, max(Xp + Xq - lo, 0), hi)
                v = min(10**14 // max(y - xp - x[q], 1), 10**9, 10**20 // (UN * max(cap_denom, 1)))
                if v * UN * cap_denom > 10**20:
                    return False, f"four-way cap failed in Checker B at strip {j}"
                a = A_mat[p][q]
                a_rev = A_mat[q][p]
                lin_sum += wp * wq * (2 * LD * a + LN * v)
                quad_sum += wp * wq * (2 * LD * a * a + LN * v * v)
                mismatch_num += wq * (LD * a * a - LN * v * v - LD * a_rev * a_rev)
            if mismatch_num > 0:
                hinge_sum += mismatch_num * mh_vec[p]

        # Exact Fraction evaluation of real row value at both endpoints f = lo/10^8 and f = hi/10^8
        const_term = Fr(lin_sum, 10**20 * LD) - Fr(hinge_sum, 10**32 * LD)
        slope_term = Fr(credit_S3, 10**32 * LD) - Fr(quad_sum, 2 * 10**26 * LD)
        for z in (lo, hi):
            f_end = Fr(z, KX)
            val_end = const_term + f_end * slope_term
            margin = val_end - target_row
            if margin < 0:
                return False, f"Checker B rational affine check failed at strip {j}, z={z}: margin={margin}"
            if min_margin is None or margin < min_margin:
                min_margin = margin

    if F * (1 + lam) + Fr(1, 10**5) > target_row:
        return False, "Checker B: target_row insufficient for F*(1+lam) + 10^-5"
    if F <= 0 or Q <= 0 or F * (Q**3) <= 3:
        return False, "Checker B: final strict inequality F*Q^3 > 3 failed"
    # Also verify exact Lean R4 integer criterion: 3540000*m^3 + 10*p^3 < tn*p^3 for LD=50, LN=9 (1+lam = 59/50 -> 3*(59/50)*10^6 = 3540000)
    if (LN, LD) == (9, 50):
        p_num, m_den = Q.numerator, Q.denominator
        if not (3540000 * (m_den**3) + 10 * (p_num**3) < tn * (p_num**3)):
            return False, "Checker B: R4 integer threshold 3540000*m^3 + 10*p^3 < tn*p^3 failed"

    if not quiet:
        print(f"  [Checker B] PASS: independent Fraction dual verified across {len(st)*2} strip endpoints (min margin={float(min_margin):.3e})")
    return True, "OK"


def strip_lean_comments(src: str) -> str:
    prev = None
    s = src
    while s != prev:
        prev = s
        s = re.sub(r"/-.*?-/", " ", s, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", " ", s)


def check_lean_literal_bridge_and_hygiene(root: pathlib.Path, W: dict) -> None:
    """Audits all `.lean` files in `src/` for escape hatches AND verifies 1-to-1 literal equivalence
    between `witness_606.json` and the 373 `Erdos41Cert606*` Lean modules."""
    src_dir = root / "src"
    lean_files = sorted(src_dir.glob("*.lean"))
    assert len(lean_files) >= 375, f"Expected >= 375 Lean files in src/, found {len(lean_files)}"

    forbidden = [
        (re.compile(r"\bsorry\b"), "sorry"),
        (re.compile(r"\badmit\b"), "admit"),
        (re.compile(r"\baxiom\s+[A-Za-z_]"), "custom axiom"),
        (re.compile(r"\bconstant\s+[A-Za-z_]"), "constant"),
        (re.compile(r"\bunsafe\b"), "unsafe"),
        (re.compile(r"@\[\s*(?:extern|implemented_by|csimp)\b"), "compiler override"),
        (re.compile(r"\bnative_decide\b"), "native_decide"),
        (re.compile(r"\bofReduceBool\b|\btrustCompiler\b"), "compiler-trust axiom"),
    ]
    for lf in lean_files:
        clean = strip_lean_comments(lf.read_text(encoding="utf-8"))
        for rx, label in forbidden:
            assert not rx.search(clean), f"Forbidden token '{label}' detected in {lf.name}"
    print(f"  [Lean Hygiene] PASS: {len(lean_files)} Lean modules scanned (0 sorry, 0 native_decide, 0 custom axioms)")

    # Exact literal bridge audit (606 blocks x 44 strips x 6 row-chunks = 264 chunk modules)
    C = "Erdos41Cert606"
    rd = lambda name: (src_dir / f"{name}.lean").read_text(encoding="utf-8")
    ints = lambda s: [int(z) for z in re.findall(r"\d+", s)]

    B_lean = [list(map(int, m)) for m in re.findall(r"⟨(\d+),\s+(\d+),\s+(\d+),\s+(\d+),\s+(\d+)⟩", rd(C + "Base"))]
    assert B_lean == W["B"], "Erdos41Cert606Base.lean blocks do not match witness_606.json"
    n = len(B_lean)
    K = 101
    w = [b[0] for b in B_lean]
    X = [b[1] for b in B_lean]
    U = W["un"]
    tn = W["tn"]
    S3 = sum(b[2] * b[3] for b in B_lean)

    main_src = rd(C)
    r_matches = re.findall(
        r"theorem r(\d+) : Rows (\d+) B 0 (\d+) := (?:r(\d+)\.join \()?Rows\.of_chk hB st(\d+)\)?",
        main_src,
    )
    expected_r = [(str(j), str(tn), str(s[2]), str(j - 1) if j else "", str(j)) for j, s in enumerate(W["strips"])]
    assert r_matches == expected_r, "Main strip-chaining theorems r0..r43 mismatch"
    assert len(W["strips"]) == 44 and "liminf_lt_of_rows hB r43 (p := 2269) (m := 2000)" in main_src

    prev = 0
    residuals = []
    chunks_checked = 0
    for j, (y, lo, hi, x) in enumerate(W["strips"]):
        d_src = rd(f"{C}S{j}D")
        assert ints(re.search(r"def x\d+ : List Nat := \[([^\]]*)\]", d_src)[1]) == x and len(x) == n and lo == prev
        prev = hi
        cols_m = re.search(r"def cs?\w*\d+ : List Col := \[([^\]]*)\]", d_src) or re.search(r": List Col := \[([^\]]*)\]", d_src)
        expected_cols = [z for p in range(n) for z in (w[p], y + x[p], 10**6 * x[p], U * max(lo - X[p], 0), max(U * X[p] - 10**11, 0))]
        assert ints(cols_m[1]) == expected_cols, f"Column literals mismatch at strip {j}"

        a_mat = [[10**14 // max(y + x[p] - x[q], 200000) for q in range(n)] for p in range(n)]
        tot = [0, 0, 0]
        t_src = rd(f"{C}S{j}")
        for c in range(6):
            s_src = rd(f"{C}S{j}C{c}")
            body = re.search(r": List Row := \[([^\]]*)\]", s_src)[1]
            rw = [int(z) if z.isdigit() else z == "true" for z in re.findall(r"\d+|true|false", body)]
            expected_rw = [
                z
                for p in range(K * c, K * c + K)
                for z in (
                    w[p],
                    B_lean[p][2],
                    B_lean[p][4],
                    2 * y + x[p] - 200000,
                    x[p] + 200000,
                    max(10**6 * max(y - x[p], 0) - 10**11, 0),
                    max(U * (min(X[p], hi) if lo < X[p] else X[p]) - 10**11, 0),
                    lo < X[p],
                )
            ]
            assert rw == expected_rw, f"Row literals mismatch at strip {j}, chunk {c}"
            s1 = s2 = s4 = 0
            for p in range(K * c, K * c + K):
                r1 = r2 = h = 0
                for q in range(n):
                    v = min(
                        10**14 // max(y - x[p] - x[q], 1),
                        10**9,
                        10**20 // (U * max(min(X[p], X[q], max(X[p] + X[q] - lo, 0), hi), 1)),
                    )
                    f_val = a_mat[p][q]
                    e = w[q]
                    r1 += e * (100 * f_val + 9 * v)
                    r2 += e * (100 * f_val * f_val + 9 * v * v)
                    h += e * (50 * f_val * f_val - 9 * v * v - 50 * a_mat[q][p] ** 2)
                s1 += w[p] * r1
                s2 += w[p] * r2
                s4 += max(B_lean[p][2] + h, 0) * B_lean[p][4]
            lit_triple = f"{s1} {s2} {s4}"
            assert re.search(rf"chunk \S+ \S+ 0 0 0 {lit_triple} = true", s_src), f"Chunk sum mismatch at ({j},{c})"
            assert f"{K * c} {K} {lit_triple} :=" in t_src, f"Seg join literal mismatch at ({j},{c})"
            tot = [u_v + v_v for u_v, v_v in zip(tot, (s1, s2, s4))]
            chunks_checked += 1

        assert f"0 {n} {tot[0]} {tot[1]} {tot[2]} :=" in t_src
        assert f"s3 (B.zip x{j}) = {S3} :=" in t_src
        assert f"st{j} : chkS {tn} {y} {lo} {hi} B x{j} = true" in t_src
        for z in (lo, hi):
            residuals.append(2 * 10**20 * tot[0] + 2 * z * S3 - z * 10**6 * tot[1] - 2 * 10**8 * tot[2] - 2 * tn * 10**14 * 50 * 10**12 * 10**8)

    assert prev == KX and min(residuals) >= 0
    print(f"  [Lean Literal Bridge] PASS: {n} blocks, 44 strips, {chunks_checked} chunk modules matched witness_606.json (min residual={min(residuals)})")


def run_tamper_controls(W: dict) -> None:
    """Verifies that BOTH independent checkers fail-closed under 4 distinct certificate corruptions."""
    tampers = []

    # Tamper 1: inflate certified row value tn by +5 (exceeding slack)
    w1 = copy.deepcopy(W)
    w1["tn"] += 5
    tampers.append(("inflated_tn", w1))

    # Tamper 2: claim stronger bound Q = 1134/1000 = 1.134 without raising F
    w2 = copy.deepcopy(W)
    w2["Q"] = [1134, 1000]
    tampers.append(("overclaimed_Q", w2))

    # Tamper 3: create a 1-unit gap between strip 10 and strip 11
    w3 = copy.deepcopy(W)
    w3["strips"][10][2] -= 1
    tampers.append(("strip_coverage_gap", w3))

    # Tamper 4: corrupt block 0 mass lower bound ml
    w4 = copy.deepcopy(W)
    w4["B"][0][3] += 10
    tampers.append(("corrupted_block_mass", w4))

    for label, bad_w in tampers:
        ok_a, _ = check_primal_strip_predicate(bad_w, quiet=True)
        ok_b, _ = check_independent_rational_dual(bad_w, quiet=True)
        assert not ok_a and not ok_b, f"TAMPER CONTROL FAILED on '{label}': ok_a={ok_a}, ok_b={ok_b}"

    print(f"  [Tamper Controls] PASS: all {len(tampers)} tampered certificates rejected by BOTH independent checkers")


def main() -> int:
    t0 = time.time()
    root = pathlib.Path(__file__).resolve().parent
    witness_path = root / "witness_606.json"
    print(f"=== Verifying Erdős Problem #41 Package ({witness_path.name}) ===")
    W = json.loads(witness_path.read_text(encoding="utf-8"))

    ok_a, msg_a = check_primal_strip_predicate(W)
    if not ok_a:
        print(f"FAIL Checker A: {msg_a}", file=sys.stderr)
        return 1

    ok_b, msg_b = check_independent_rational_dual(W)
    if not ok_b:
        print(f"FAIL Checker B: {msg_b}", file=sys.stderr)
        return 1

    check_lean_literal_bridge_and_hygiene(root, W)
    run_tamper_controls(W)

    print(f"=== ALL CHECKS PASSED in {time.time() - t0:.2f}s (Q < 2269/2000 = 1.1345, tamper controls OK) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
