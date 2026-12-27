# Erdős Problem #41 — Standalone Lean 4 Kernel-Verified Upper Bound (`< 2269/2000 = 1.1345`) & Cubic Profile Exclusion (`PARTIAL`)

Self-contained Lean 4 (`v4.37.1` + Mathlib `v4.37.1`) and zero-dependency Python 3 verification package proving a new partial upper bound and a qualitative multiscale profile-exclusion theorem for infinite $B_3$ sequences in [Erdős Problem #41](https://www.erdosproblems.com/41).

> **Honest Scope (`PARTIAL`)**: Erdős Problem #41 ($\liminf_{N \to \infty} |A \cap [1, N]| / N^{1/3} = 0$ for every infinite $B_3$ set $A \subseteq \mathbb{N}$) remains **open**. Both theorems proved here are **100% formalized end-to-end in Lean 4** (zero unformalized analytic paper bridges, zero external published theorems, `0 sorry`, `0 native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).

---

## Summary of Kernel-Verified Theorems (`src/AxiomAudit.lean`)

Using the verbatim `NtupleCondition` definition from `FormalConjectures/ErdosProblems/41.lean` (`formal-conjecture.lean`):

### 1. Quantitative Upper Bound: $\liminf < \frac{2269}{2000} = 1.1345$
- **Theorem**: `Erdos41Cert606.erdos_41_liminf_lt` / `Erdos41Audit.erdos_41_liminf_lt_2269_div_2000`
  ```lean
  theorem erdos_41_liminf_lt_2269_div_2000
      (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
      Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < (2269 / 2000 : ℝ)
  ```
- **Context**: Improves upon the best previously published partial upper bound (`< 22771/20000 = 1.13855`) while formalizing the entire analytic chain (asymptotic cubic trial reduction, $B_3$ signed-sum injectivity, harmonic packing, discrete fourth-degree telescoping coupling, four-way capped reverse tangents, and common-marginal deficit pooling across 606 rank blocks × 44 strips) directly inside the Lean 4 kernel.
- **Low-Memory Proof Engineering**: All 308 strip and row-chunk certificate modules (`src/Erdos41Cert606S*.lean`) are Mathlib-free (`~0.68 GB` peak RSS and `~5.3 s` per 101-row chunk).

### 2. Qualitative Cubic Profile Exclusion (`no_density_cubic`)
- **Theorems**: `Erdos41Dyadic.no_density_cubic` & `Erdos41Dyadic.profile_exclusion_local` (`src/DyadicProfileExclusion.lean`, 28 theorems, 6 surgical Mathlib imports, `~6 s` elaboration)
  ```lean
  theorem erdos_41_no_density_cubic
      (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
      (c : ℝ) (hd : Erdos41Dyadic.DensityCubic a c) : False
  ```
- **Content**: No strictly increasing $B_3$ sequence $a_1 < a_2 < \dots$ can satisfy $a_t / t^3 \to c$ — **not even in natural density** — for any real constant $c \in \mathbb{R}$, with an explicit quantitative lower bound on bad ranks across dyadic shells even when local cubic coefficients $c_j \in [0, C]$ drift by scale (`erdos_41_multiscale_profile_exclusion`).

---

## Independent Verification (1 Command Each)

### 1. Fast Dual-Checker, Lean-Literal Bridge & Tamper-Control Suite (Pure Python 3 Stdlib, ~15 s)
```bash
python3 -I verify_all.py
```
Runs two independent exact (`int` and `fractions.Fraction`) certificate verifiers on `witness_606.json`, audits all 375 `.lean` files in `src/` for forbidden tokens (`sorry`, `native_decide`, custom axioms) and 1-to-1 literal equivalence across all 264 row-chunk modules, and verifies that 4 distinct certificate tampers are strictly rejected by both checkers.

### 2. Full Standalone Lean 4 Kernel Build & `#print axioms` Audit
```bash
lake exe cache get && lake build
```
Toolchain: `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1` (pinned in `lake-manifest.json`). Building `AxiomAudit` prints the kernel axiom footprint (`[propext, Classical.choice, Quot.sound]`) for every exported theorem.

---

## Repository Structure

- `src/AxiomAudit.lean`: Top-level `FormalConjectures` statement match (`Iff.rfl`), theorem exports, and `#print axioms` audit.
- `src/Erdos41ZeroBridge.lean`, `src/Erdos41Dilation.lean`, `src/Erdos41D4.lean`, `src/Erdos41Reverse.lean`, `src/Erdos41Strip*.lean`, `src/Erdos41Chunk*.lean`: Complete Lean 4 analytic reduction and row-chunked soundness proofs.
- `src/Erdos41Cert606*.lean`: Mathlib-free exact integer certificate modules (606 rank blocks × 44 strips × 6 row-chunks = 264 chunk modules + 44 strip assemblies + base/main).
- `src/DyadicProfileExclusion.lean`: Self-contained Lean 4 proof of `no_density_cubic` and `profile_exclusion_local`.
- `AUDIT_BRIDGE.md`: Complete line-by-line mapping from every `witness_606.json` field and `verify_all.py` check to the exact mathematical inequality and Lean 4 lemma (`Zero external theorems used`).
- `verify_all.py`, `witness_606.json`, `formal-conjecture.lean`: Independent Python dual verifier, tamper test suite, JSON witness, and reference statement from `FormalConjectures`.

## Attribution & License

Prepared by Fabio Italiano with AI-assisted formalization and verification (`Claude Opus 5.6`, `Claude Fable 5.2`, Lean 4.37.1 / Mathlib). Released under the Apache-2.0 License (`LICENSE`).
