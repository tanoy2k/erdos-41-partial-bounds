import Erdos41Cert606
import DyadicProfileExclusion

/-!
# Top-Level Statement Match & Kernel Axiom Audit for Erdős Problem #41 (`PARTIAL`)

Restates `NtupleCondition` verbatim from `FormalConjectures/ErdosProblems/41.lean` (copied in
`formal-conjecture.lean`), proves definitional equivalence (`Iff.rfl`) with both internal modules,
and exports the two main self-contained theorems:

1. `erdos_41_liminf_lt_2269_div_2000`:
   For every infinite $B_3$ set $A \subseteq \mathbb{N}$ (`NtupleCondition A 3`),
   $$\liminf_{N \to \infty} \frac{|A \cap [1, N]|}{N^{1/3}} < \frac{2269}{2000} = 1.1345.$$

2. `erdos_41_no_density_cubic` & `erdos_41_multiscale_profile_exclusion`:
   No strictly increasing $B_3$ sequence $a : \mathbb{N} \to \mathbb{N}$ satisfies $a_t / t^3 \to c$
   even in natural density for any real $c \in \mathbb{R}$, with an explicit multiscale bad-rank lower bound.

Erdős Problem #41 as a whole ($\liminf = 0$) remains open.
-/

namespace Erdos41Audit

open Filter Set

/-- Verbatim copy of `Erdos41.NtupleCondition` from `FormalConjectures/ErdosProblems/41.lean`. -/
def NtupleCondition {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

theorem ntupleCondition_iff_zeroBridge {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) :
    NtupleCondition A n ↔ Erdos41ZeroBridge.NtupleCondition A n :=
  Iff.rfl

theorem ntupleCondition_iff_dyadic {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) :
    NtupleCondition A n ↔ Erdos41Dyadic.NtupleCondition A n :=
  Iff.rfl

/-- **Main Quantitative Upper Bound (`< 2269/2000 = 1.1345`)**:
100% Lean 4 kernel-verified (`0 sorry`, `0 native_decide`, zero external unformalized bridges). -/
theorem erdos_41_liminf_lt_2269_div_2000
    (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < (2269 / 2000 : ℝ) :=
  (Erdos41Cert606.erdos_41_liminf_lt A h_triple h_infinite).trans_eq (by norm_num)

/-- **Qualitative Profile Exclusion (`no_density_cubic`)**:
No infinite $B_3$ sequence $a_1 < a_2 < \dots$ converges in natural density to $c \cdot t^3$ for any $c \in \mathbb{R}$. -/
theorem erdos_41_no_density_cubic
    (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
    (c : ℝ) (hd : Erdos41Dyadic.DensityCubic a c) : False :=
  Erdos41Dyadic.no_density_cubic a ha hA c hd

/-- **Multiscale Shell Profile Exclusion**:
Explicit lower bound on bad ranks across $J$ dyadic shells even when cubic coefficients $c_j \in [0, C]$ drift by scale. -/
theorem erdos_41_multiscale_profile_exclusion
    (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
    (C : ℕ) (c : ℕ → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hcC : ∀ j, c j ≤ C) (m J : ℕ)
    (hJ : 108 * (C + 3) + 1 ≤ J) (hm : 36 * 4 ^ J ≤ m) :
    m ≤ 10368 * 4 ^ J * ∑ j ∈ Finset.range J, (Erdos41Dyadic.LBad a c m j).card :=
  Erdos41Dyadic.profile_exclusion_local a ha hA C c hc0 hcC m J hJ hm

end Erdos41Audit

#print axioms Erdos41Cert606.erdos_41_liminf_lt
#print axioms Erdos41Audit.erdos_41_liminf_lt_2269_div_2000
#print axioms Erdos41Audit.erdos_41_no_density_cubic
#print axioms Erdos41Audit.erdos_41_multiscale_profile_exclusion
