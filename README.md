# Erdős Problem #41 (Lower Density of Infinite $B_3$ Sequences) — Verified Partial Bounds & Lean 4 Kernels

This repository contains **zero-dependency, pure Python 3** exact rational certificates, independent dual auditors, structural obstructions, and **Lean 4 (`Mathlib4`, zero `sorry`)** formalizations establishing **partial results** on canonical [Erdős Problem #41](https://erdosproblemaday.com/problem/41) (`NtupleCondition A 3` in Google DeepMind *Formal Conjectures*):

> *Let $A \subseteq \mathbb{N}$ be an infinite set such that all triple sums $a + b + c$ ($a, b, c \in A$) are distinct up to permutation of the summands (allowing repeated summands). Is it true that*
> $$\liminf_{N \to \infty} \frac{|A \cap \{1, \dots, N\}|}{N^{1/3}} = 0\text{?}$$

> **Epistemic scope:** Canonical Erdős Problem #41 (\$500 prize) remains **OPEN**. A positive upper bound on the $\liminf$ neither proves $\liminf = 0$ nor supplies an infinite counterexample; all claims below are strictly scoped to their stated quantitative bounds, structural classes, and kernel-checked finite lemmas.
>
> **External-Referee Audit Bridge (`v1.1.0` / Review `5ufbkv`):** See **[`AUDIT_BRIDGE.md`](AUDIT_BRIDGE.md)** for the complete **1-to-1 Certificate-to-Inequality Mapping Table** (tracing the analytic chain from $\liminf$, finite-$M$ Fubini coupling, two-chart Jensen bounds, and 441-box deficit pooling down to `verify_certificate.py` and $F Q^3 > 3$) plus pinned **Lean 4 (`v4.37.1`)** one-command build configs (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

---

## 1. Summary of Certified Partial Results

| Result | Quantitative / Structural Bound | Proof, Verifiers & Lean 4 |
|---|---|---|
| **1. Coupled Random-Anchor & Asymmetric Signed-Budget Upper Bound (Main Quantitative Record)** | For **every** infinite multiset $B_3$ set $A \subseteq \mathbb{N}$, $$\liminf_{N\to\infty}\frac{|A\cap[1,N]|}{N^{1/3}} \le \left(\frac{3}{F}\right)^{1/3} < \frac{22771}{20000} = \mathbf{1.13855}$$ with exact certified envelope constant $F = \frac{20329}{10000}$ ($\frac{3}{F} \approx 1.475724$), improving Green (2001, $1.518294$), Parobek (Nov 2026, $1.199856$), and Voskresenskii (Dec 20, 2026, `10.5281/zenodo.25465347`, $53/46 \approx 1.152174$). | `proofs/coupled_anchor_113855_proof.md` · `verify_certificate.py` · `audit_certificate.py` · `global_witness.json` · `lean/SignedBudget.lean` |
| **2. Compact Elementary Pooled-Reverse Fallback Bound** | Independent lightweight (`23 KB` witness, `< 3 s`) one-sided signed-packing bound $$\liminf_{N\to\infty}\frac{|A\cap[1,N]|}{N^{1/3}} < \frac{22955201}{20000000} = \mathbf{1.14776005}$$ certified by both intersection-interval and dominance-interval checkers. | `proofs/pooled_reverse_114776_proof.md` · `pooled_reverse_verify.py` · `pooled_reverse_audit.py` · `pooled_reverse_witness.json` |
| **3. Finite-Template & Bose–Chowla Majorant Deterioration Theorem** | Under $A(N) \ge c N^{1/3}$, nested dyadic $L^2$ energy plateaus force quantitative discrepancy deterioration across positive-frequency dyadic shells for subsets covered by upper-uniform finite templates. | `proofs/template_exclusion.md` · `proofs/gap_condensation.md` · `verify_template_exclusion.py` · `lean/DiscreteEnergyPlateau.lean` |
| **4. Hereditary Digit-Bias Exclusion & Harmonic Rank-Law Regularity** | Sixth-moment Riesz-product exponential cardinality bounds against radix-biased subsets of $B_3$ sets (`6m^3 - 9m^2 + 4m` triple energy), affine shell scarcity, and conditional absolute continuity of harmonic limiting rank laws of $a_n/n^3$. | `proofs/digit_normality.md` · `proofs/rank_law.md` · `proofs/affine_scarcity.md` · `verify_digit_normality.py` · `rank_law_verify.py` · `affine_scarcity_verify.py` |

---

## 2. One-Command Independent Verification (Pure Python 3, Zero Dependencies)

Requires **only the Python 3 standard library** (exact `fractions.Fraction` and arbitrary-precision `int` arithmetic; zero floating-point trust, zero third-party packages):

```bash
python3 verify_all.py
```

This authenticates all files in `SHA256SUMS.txt`, runs both independent zero-argument checkers for the `1.13855` theorem (`verify_certificate.py` and `audit_certificate.py`), runs negative tamper controls on temporary witness copies, and executes all fallback and structural verifiers (`pooled_reverse_verify.py`, `pooled_reverse_audit.py`, `verify_template_exclusion.py`, `verify_digit_normality.py`, `rank_law_verify.py`, `affine_scarcity_verify.py`).

### Reproducible Lean 4 Kernel Build (`leanprover/lean4:v4.37.1` + `Mathlib4 v4.37.1`)

The repository root includes `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml` (`pp.unicode.fun = true`, default target `Erdos41Lean`), and `lake-manifest.json` (`mathlib` pinned to `v4.37.1` / `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). With [`elan`](https://github.com/leanprover/elan) installed, download precompiled Mathlib `.olean` cache and build all three Lean 4 files in two commands (no extra flags needed):

```bash
lake exe cache get
lake build
```

Or run individual files / combined Python + Lean verification:

```bash
# Single-file cold kernel check (0 sorry, 0 native_decide, standard axioms only):
lake env lean lean/SignedBudget.lean
lake env lean lean/DiscreteEnergyPlateau.lean
lake env lean lean/CantorGeometry.lean

# Unified Python 3 + Lean 4 check:
python3 verify_all.py --with-lean
```

- `lean/SignedBudget.lean`: formalizes finite positive and asymmetric signed harmonic packing (`signed_harmonic_packing`: $\sum_{a \in s} P_\lambda(f(a)) \le H_p + \lambda H_n$).
- `lean/DiscreteEnergyPlateau.lean`: formalizes the finite plateau correlation inequality and integer cell-overlap bridge (`DiscreteEnergyPlateau.finite_plateau_correlation`, `DiscreteEnergyPlateau.cell_overlap_output`).
- `lean/CantorGeometry.lean`: formalizes all eight dyadic shell separation and nonresonance lemmas for the continuum packing countermodel (`proofs/` reference).

---

## 3. Prior Literature & Context
- B. Green, *The number of squares and $B_h[g]$ sets*, Acta Arith. **100** (2001), 365–390: finite-$B_3$ ceiling $(7/2)^{1/3} \approx 1.518294$.
- L. Parobek, *A liminf bound for infinite $B_3$ sequences* (Nov 2026 preprint): $\liminf A(N)/N^{1/3} \le 1.199856\dots$.
- A. Voskresenskii, *Upper Bounds, Coupling Laws, and First-Moment Barriers for Lower Densities of Infinite $B_{2k+1}$ Sets and Sidon Sequences* (Dec 20, 2026, Zenodo `doi:10.5281/zenodo.25465347`): $\liminf A(N)/N^{1/3} < 53/46 \approx 1.152174$ ($L^3 < 1529/1000$).

---

## 4. AI & Methodology Attribution (Transparency Statement)

These results were developed and audited during an AI-assisted iterative mathematical investigation directed by **Fabio Italiano**:
- **AI Planning & Adversarial Audit**: `gpt-6.3-astra` — coordinated mathematical decomposition, audited exact multiset $B_3$ quantifiers against `FormalConjectures/ErdosProblems/41.lean`, enforced finite-$M$ Fubini and exact rational outward rounding, and conducted independent adversarial audits.
- **Computational Search, Lean 4 & Proof Drafting**: `gpt-6.2-sol` — implemented dual inner/outer deficit pooling, coupled random-anchor surplus enclosures, independent rational auditors, and Lean 4 formalizations.
- **Human Author & Final Verification**: Fabio Italiano — directed problem strategy, literature benchmarking, and independently executed `python3 verify_all.py` in a clean pure-Python 3 environment.

All mathematical and computational claims stand **100% independently of any AI system** via the deterministic pure-Python 3 and Lean 4 artifacts in this repository.

---

## 5. License
Licensed under **Apache-2.0**.
