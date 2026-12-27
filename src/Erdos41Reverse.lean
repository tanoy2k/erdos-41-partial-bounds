import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Nth
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Card
import Erdos41General

/-!
# Erdős #41, iteration 9 (thread A): the reverse signed ledger

Outputs `a_i + a_j - a_k` with `i < j < k` (the largest index is the subtracted one) may be
positive, negative or zero. Together with the forward outputs (`i, k < j`), these satisfy:
* positive outputs (forward and reverse together) are distinct integers in `[1, 2 a_M]`;
* the absolute values of negative reverse outputs are distinct integers in `[1, a_M]`;
* at most one reverse triple has output `0`.
So `Σ_fwd 1/s + Σ_rev hλ(s) ≤ H(2a_M) + λ H(a_M) + V` (`packing_rev`).

The reverse signed tangent (`rev_tangent`, `rev_tangent_norm`) is
`λ = u²/(1+2u)`, `t ≥ u > 0`, `0 < |z| ≤ 1`  ⟹  `hλ(z) ≥ λ (2/t + z/t²)`.
It is averaged over `d`-subsets with rank-dependent slopes (`rev_row`). The affine terms are
aggregated by the common marginal (`Erdos41D4.common_marginal_loc`). They are combined with the
forward ledger (`Erdos41General.row_lower`) into a single marginal coefficient, and that
coefficient is checked to be `≤ 0` before the ceiling `a_j ≤ C j³` is used (`rev_ceiling_ge`).
This is a PARTIAL result; it does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41Reverse

open Erdos41ZeroBridge Erdos41Dilation Erdos41Marginal Erdos41General

/-! ## scalar reverse tangent -/

/-- signed reciprocal: `1/s` for `s > 0`, `λ/|s|` for `s < 0`, and `V` at `s = 0`. -/
noncomputable def hl (lm V s : ℝ) : ℝ := if 0 < s then s⁻¹ else if s < 0 then lm * (-s)⁻¹ else V

theorem hl_nonneg {lm V s : ℝ} (hlm : 0 ≤ lm) (hV : 0 ≤ V) : 0 ≤ hl lm V s := by
  unfold hl
  split_ifs with h1 h2
  · exact (inv_pos.mpr h1).le
  · exact mul_nonneg hlm (inv_pos.mpr (by linarith)).le
  · exact hV

/-- **Reverse signed tangent** (unnormalized). If `λ(1+2u) ≤ u²`, `τ ≥ 0`, and `τ u s ≤ 1` when
`s > 0`, then `λ(2τ + τ² s) ≤ hλ(s)`. The negative branch is the exact square
`λ/(-s) - λ(2τ+τ²s) = λ(1+τs)²/(-s)`; the positive branch is the endpoint check
`λ(2q + q²) ≤ λ(2/u + 1/u²) ≤ 1` for `q = τ s ≤ 1/u`. -/
theorem rev_tangent {u lm V τ s : ℝ} (hu : 0 < u) (hlm : 0 ≤ lm) (hlmu : lm * (1 + 2 * u) ≤ u ^ 2)
    (hτ : 0 ≤ τ) (hpos : 0 < s → τ * u * s ≤ 1) (hzero : s = 0 → 2 * lm * τ ≤ V) :
    lm * (2 * τ + τ ^ 2 * s) ≤ hl lm V s := by
  unfold hl
  split_ifs with h1 h2
  · have hq := hpos h1
    have hq0 : 0 ≤ τ * s := mul_nonneg hτ h1.le
    have h3 : (2 * (τ * s) + (τ * s) ^ 2) * u ^ 2 ≤ 1 + 2 * u := by
      have hp1 : τ * s * u ≤ 1 := by linarith [show τ * u * s = τ * s * u by ring]
      have hp0 : 0 ≤ τ * s * u := mul_nonneg hq0 hu.le
      have e : (2 * (τ * s) + (τ * s) ^ 2) * u ^ 2 = 2 * u * (τ * s * u) + (τ * s * u) ^ 2 := by
        ring
      rw [e]
      have h4 : (τ * s * u) ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
      have h5 : 2 * u * (τ * s * u) ≤ 2 * u := by nlinarith
      linarith
    have key : lm * (2 * (τ * s) + (τ * s) ^ 2) ≤ 1 := by
      have hu2 : 0 < u ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h3 hlm
      have h5 : lm * (2 * (τ * s) + (τ * s) ^ 2) * u ^ 2 ≤ u ^ 2 := by nlinarith
      by_contra hc
      push Not at hc
      nlinarith
    have e : lm * (2 * τ + τ ^ 2 * s) = lm * (2 * (τ * s) + (τ * s) ^ 2) / s := by
      field_simp
    rw [e, ← one_div]
    exact div_le_div_of_nonneg_right key h1.le
  · obtain ⟨y, rfl⟩ : ∃ y, s = -y := ⟨-s, by ring⟩
    have hn : 0 < y := by linarith
    rw [neg_neg]
    have e : lm * y⁻¹ = lm * (2 * τ + τ ^ 2 * -y) + lm * (1 - τ * y) ^ 2 / y := by
      field_simp; ring
    rw [e]
    have : 0 ≤ lm * (1 - τ * y) ^ 2 / y := by positivity
    linarith
  · have hs : s = 0 := by linarith
    rw [hs, mul_zero, add_zero]
    have := hzero hs
    linarith

/-- **Normalized reverse tangent** (as stated in the task): `λ = u²/(1+2u)`, `t ≥ u > 0`,
`z ≠ 0`, `|z| ≤ 1` ⟹ `hλ(z) ≥ λ (2/t + z/t²)`. -/
theorem rev_tangent_norm {u t z : ℝ} (hu : 0 < u) (ht : u ≤ t) (hz0 : z ≠ 0) (hz : |z| ≤ 1) :
    u ^ 2 / (1 + 2 * u) * (2 / t + z / t ^ 2) ≤
      (if 0 < z then z⁻¹ else u ^ 2 / (1 + 2 * u) * (-z)⁻¹) := by
  have ht0 : 0 < t := hu.trans_le ht
  have hlm : 0 ≤ u ^ 2 / (1 + 2 * u) := by positivity
  have hlmu : u ^ 2 / (1 + 2 * u) * (1 + 2 * u) ≤ u ^ 2 := by
    rw [div_mul_cancel₀]; positivity
  have h := rev_tangent (V := 0) (τ := t⁻¹) (s := z) hu hlm hlmu (inv_pos.mpr ht0).le
    (fun hpz => by
      have hz1 : z ≤ 1 := (le_abs_self z).trans hz
      have : t⁻¹ * u ≤ 1 := by rw [inv_mul_le_iff₀ ht0]; linarith
      nlinarith)
    (fun h0 => absurd h0 hz0)
  have e : u ^ 2 / (1 + 2 * u) * (2 * t⁻¹ + t⁻¹ ^ 2 * z) = u ^ 2 / (1 + 2 * u) * (2 / t + z / t ^ 2) := by
    field_simp
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  unfold hl
  split_ifs with h1 h2 <;> first | rfl | (exfalso; exact hz0 (by linarith))

/-! ## the reverse family and the shared signed packing -/

/-- reverse index triples `⟨k, (i, j)⟩` with `1 ≤ i < j < k ≤ M`. -/
def R (M : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.Icc 1 M).sigma (fun k => ((Finset.Ico 1 k).offDiag).filter (fun p => p.1 < p.2))

theorem mem_R {M : ℕ} {x : Σ _ : ℕ, ℕ × ℕ} :
    x ∈ R M ↔ (1 ≤ x.1 ∧ x.1 ≤ M) ∧ (1 ≤ x.2.1 ∧ x.2.1 < x.1) ∧ (1 ≤ x.2.2 ∧ x.2.2 < x.1) ∧
      x.2.1 < x.2.2 := by
  simp only [R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Ico,
    Finset.mem_Icc]
  constructor
  · rintro ⟨h1, ⟨h2, h3, -⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, ⟨h2, h3, by omega⟩, h4⟩

/-- reverse signed output `a_i + a_j - a_k`. -/
noncomputable def rv (A : Set ℕ) (x : Σ _ : ℕ, ℕ × ℕ) : ℤ :=
  (rank A x.2.1 : ℤ) + rank A x.2.2 - rank A x.1

/-- the multiset `B₃` condition applied to `x + y + z' = x' + y' + z`. -/
theorem triple_facts {A : Set ℕ} (h3 : NtupleCondition A 3) {x y z x' y' z' : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A) (hz' : z' ∈ A)
    (h : x + y + z' = x' + y' + z) :
    (z = x ∨ z = y ∨ z = z') ∧ (x = x' ∨ x = y' ∨ x = z) ∧ (y = x' ∨ y = y' ∨ y = z) := by
  have hm := h3 {x, y, z'} {x', y', z}
    (by intro a ha; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption)
    (by intro a ha; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption)
    (by simp) (by simp) (by simp; omega)
  have mz : z ∈ ({x, y, z'} : Multiset ℕ) := hm ▸ (by simp)
  have mx : x ∈ ({x', y', z} : Multiset ℕ) := hm ▸ (by simp)
  have my : y ∈ ({x', y', z} : Multiset ℕ) := hm ▸ (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at mz mx my
  exact ⟨mz, mx, my⟩

/-- positive family: forward triples and positive reverse triples. -/
noncomputable def Ppos (A : Set ℕ) (M : ℕ) : Finset ((Σ _ : ℕ, ℕ × ℕ) ⊕ (Σ _ : ℕ, ℕ × ℕ)) :=
  (T M).disjSum ((R M).filter (fun x => 0 < rv A x))

noncomputable def fpos (A : Set ℕ) : (Σ _ : ℕ, ℕ × ℕ) ⊕ (Σ _ : ℕ, ℕ × ℕ) → ℤ :=
  Sum.elim (sv A) (rv A)

theorem rv_injOn {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) :
    Set.InjOn (rv A) (↑(R M) : Set (Σ _ : ℕ, ℕ × ℕ)) := by
  rintro ⟨k, i, j⟩ hx ⟨k', i', j'⟩ hy h
  rw [Finset.mem_coe, mem_R] at hx hy
  simp only at hx hy
  obtain ⟨⟨hk1, -⟩, ⟨hi1, hik⟩, ⟨hj1, hjk⟩, hij⟩ := hx
  obtain ⟨⟨hk1', -⟩, ⟨hi1', hik'⟩, ⟨hj1', hjk'⟩, hij'⟩ := hy
  simp only [rv] at h
  have r1 := rank_lt hA hi1 hij
  have r2 := rank_lt hA hj1 hjk
  have r1' := rank_lt hA hi1' hij'
  have r2' := rank_lt hA hj1' hjk'
  obtain ⟨mz, mx, my⟩ := triple_facts h3 (rank_mem hA i).1 (rank_mem hA j).1 (rank_mem hA k).1
    (rank_mem hA i').1 (rank_mem hA j').1 (rank_mem hA k').1 (by omega)
  have ex : rank A i = rank A i' ∧ rank A j = rank A j' ∧ rank A k = rank A k' := by omega
  have e1 := rank_inj hA hi1 hi1' ex.1
  have e2 := rank_inj hA hj1 hj1' ex.2.1
  have e3 := rank_inj hA hk1 hk1' ex.2.2
  subst e1 e2 e3
  rfl

theorem fpos_injOn {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) :
    Set.InjOn (fpos A) (↑(Ppos A M) : Set ((Σ _ : ℕ, ℕ × ℕ) ⊕ (Σ _ : ℕ, ℕ × ℕ))) := by
  rintro (x | x) hx (y | y) hy h
  · simp only [Finset.mem_coe, Ppos, Finset.inl_mem_disjSum] at hx hy
    simp only [fpos, Sum.elim_inl] at h
    rw [sv_injOn h3 hA M hx hy h]
  · exfalso
    simp only [Finset.mem_coe, Ppos, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.mem_filter] at hx hy
    simp only [fpos, Sum.elim_inl, Sum.elim_inr] at h
    obtain ⟨j, i, k⟩ := x
    obtain ⟨k', i', j'⟩ := y
    rw [mem_T] at hx
    rw [mem_R] at hy
    simp only at hx hy
    obtain ⟨⟨hj1, -⟩, ⟨hi1, hij⟩, ⟨hk1, hkj⟩, hik⟩ := hx
    obtain ⟨⟨⟨hk1', -⟩, ⟨hi1', hik'⟩, ⟨hj1', hjk'⟩, hij'⟩, -⟩ := hy
    simp only [sv, rv] at h
    have r1 := rank_lt hA hi1 hij
    have r2 := rank_lt hA hk1 hkj
    have r3 : rank A k ≠ rank A i := fun e => hik (rank_inj hA hi1 hk1 e.symm)
    have r1' := rank_lt hA hi1' hij'
    have r2' := rank_lt hA hj1' hjk'
    obtain ⟨mz, mx, my⟩ := triple_facts h3 (rank_mem hA i).1 (rank_mem hA j).1 (rank_mem hA k).1
      (rank_mem hA i').1 (rank_mem hA j').1 (rank_mem hA k').1 (by omega)
    omega
  · exfalso
    simp only [Finset.mem_coe, Ppos, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.mem_filter] at hx hy
    simp only [fpos, Sum.elim_inl, Sum.elim_inr] at h
    obtain ⟨j, i, k⟩ := y
    obtain ⟨k', i', j'⟩ := x
    rw [mem_T] at hy
    rw [mem_R] at hx
    simp only at hx hy
    obtain ⟨⟨hj1, -⟩, ⟨hi1, hij⟩, ⟨hk1, hkj⟩, hik⟩ := hy
    obtain ⟨⟨⟨hk1', -⟩, ⟨hi1', hik'⟩, ⟨hj1', hjk'⟩, hij'⟩, -⟩ := hx
    simp only [sv, rv] at h
    have r1 := rank_lt hA hi1 hij
    have r2 := rank_lt hA hk1 hkj
    have r3 : rank A k ≠ rank A i := fun e => hik (rank_inj hA hi1 hk1 e.symm)
    have r1' := rank_lt hA hi1' hij'
    have r2' := rank_lt hA hj1' hjk'
    obtain ⟨mz, mx, my⟩ := triple_facts h3 (rank_mem hA i).1 (rank_mem hA j).1 (rank_mem hA k).1
      (rank_mem hA i').1 (rank_mem hA j').1 (rank_mem hA k').1 (by omega)
    omega
  · simp only [Finset.mem_coe, Ppos, Finset.inr_mem_disjSum, Finset.mem_filter] at hx hy
    simp only [fpos, Sum.elim_inr] at h
    rw [rv_injOn h3 hA M hx.1 hy.1 h]

theorem rv_le {A : Set ℕ} (hA : A.Infinite) {M : ℕ} {x : Σ _ : ℕ, ℕ × ℕ} (hx : x ∈ R M) :
    rv A x < rank A x.2.1 ∧ -rv A x < rank A M := by
  rw [mem_R] at hx
  obtain ⟨⟨hk1, hkM⟩, ⟨hi1, hik⟩, ⟨hj1, hjk⟩, hij⟩ := hx
  have r1 := rank_lt hA hj1 hjk
  have r2 := rank_le hA hk1 hkM
  have r3 := (rank_mem hA x.2.1).2
  have r4 := (rank_mem hA x.2.2).2
  simp only [rv]
  constructor <;> omega

/-- positive outputs: forward plus positive reverse, in `[1, 2 a_M]`. -/
theorem packing_pos {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) :
    ∑ x ∈ T M, ((sv A x : ℤ) : ℝ)⁻¹ + ∑ x ∈ (R M).filter (fun x => 0 < rv A x), ((rv A x : ℤ) : ℝ)⁻¹
      ≤ hsum (2 * rank A M) := by
  have h := int_harmonic_packing (Ppos A M) (fpos A) (2 * rank A M) (fpos_injOn h3 hA M)
    (by
      rintro (x | x) hx
      · simp only [Ppos, Finset.inl_mem_disjSum] at hx
        simp only [fpos, Sum.elim_inl]
        exact ⟨by linarith [(sv_bounds hA hx).1], (sv_bounds hA hx).2⟩
      · simp only [Ppos, Finset.inr_mem_disjSum, Finset.mem_filter] at hx
        simp only [fpos, Sum.elim_inr]
        have h1 := (rv_le hA hx.1).1
        have hm := mem_R.mp hx.1
        have h2 := rank_le hA hm.2.1.1 (hm.2.1.2.le.trans hm.1.2)
        push_cast
        constructor <;> omega)
  simpa [Ppos, Finset.sum_disjSum, fpos] using h

/-- negative reverse outputs: absolute values in `[1, a_M]`. -/
theorem packing_neg {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) :
    ∑ x ∈ (R M).filter (fun x => rv A x < 0), (((-rv A x : ℤ)) : ℝ)⁻¹ ≤ hsum (rank A M) := by
  refine int_harmonic_packing _ (fun x => -rv A x) (rank A M) ?_ ?_
  · intro x hx y hy h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact rv_injOn h3 hA M hx.1 hy.1 (by simpa using h)
  · intro x hx
    rw [Finset.mem_filter] at hx
    have := (rv_le hA hx.1).2
    constructor <;> omega

theorem zero_card {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) :
    ((R M).filter (fun x => rv A x = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  rw [Finset.mem_filter] at hx hy
  exact rv_injOn h3 hA M hx.1 hy.1 (by rw [hx.2, hy.2])

/-- **Shared signed packing** for the forward and reverse ledgers. -/
theorem packing_rev {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) {lm V : ℝ}
    (hlm : 0 ≤ lm) (hV : 0 ≤ V) :
    ∑ x ∈ T M, ((sv A x : ℤ) : ℝ)⁻¹ + ∑ x ∈ R M, hl lm V ((rv A x : ℤ) : ℝ)
      ≤ hsum (2 * rank A M) + lm * hsum (rank A M) + V := by
  have hp := packing_pos h3 hA M
  have hn := packing_neg h3 hA M
  have hz := zero_card h3 hA M
  rw [← Finset.sum_filter_add_sum_filter_not (R M) (fun x => 0 < rv A x)]
  rw [← Finset.sum_filter_add_sum_filter_not ((R M).filter (fun x => ¬ 0 < rv A x))
    (fun x => rv A x < 0)]
  have e1 : ∑ x ∈ (R M).filter (fun x => 0 < rv A x), hl lm V ((rv A x : ℤ) : ℝ) =
      ∑ x ∈ (R M).filter (fun x => 0 < rv A x), ((rv A x : ℤ) : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    have : (0 : ℝ) < ((rv A x : ℤ) : ℝ) := by exact_mod_cast hx.2
    simp [hl, this]
  have hf : ((R M).filter (fun x => ¬ 0 < rv A x)).filter (fun x => rv A x < 0) =
      (R M).filter (fun x => rv A x < 0) := by
    ext x; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  have hf2 : ((R M).filter (fun x => ¬ 0 < rv A x)).filter (fun x => ¬ rv A x < 0) =
      (R M).filter (fun x => rv A x = 0) := by
    ext x; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
  rw [hf, hf2, e1]
  have e2 : ∑ x ∈ (R M).filter (fun x => rv A x < 0), hl lm V ((rv A x : ℤ) : ℝ) =
      lm * ∑ x ∈ (R M).filter (fun x => rv A x < 0), (((-rv A x : ℤ)) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    have h1 : ¬ (0 : ℝ) < ((rv A x : ℤ) : ℝ) := by
      have : ((rv A x : ℤ) : ℝ) < 0 := by exact_mod_cast hx.2
      linarith
    have h2 : ((rv A x : ℤ) : ℝ) < 0 := by exact_mod_cast hx.2
    simp only [hl, h1, h2, ite_false, ite_true]
    push_cast; ring
  have e3 : ∑ x ∈ (R M).filter (fun x => rv A x = 0), hl lm V ((rv A x : ℤ) : ℝ) =
      ((R M).filter (fun x => rv A x = 0)).card * V := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    simp [hl, hx.2]
  rw [e2, e3]
  have hz' : (((R M).filter (fun x => rv A x = 0)).card : ℝ) * V ≤ V := by
    have : (((R M).filter (fun x => rv A x = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hz
    nlinarith
  have := mul_le_mul_of_nonneg_left hn hlm
  linarith

/-! ## reverse rank tangents averaged over `d`-subsets -/

/-- rank-pair slopes `φ`, extended by `0` off the off-diagonal rank square. -/
noncomputable def th (d : ℕ) (φ : ℕ → ℕ → ℝ) (r s : ℕ) : ℝ :=
  if r < d ∧ s < d ∧ r ≠ s then φ r s else 0

theorem th_diag (d : ℕ) (φ : ℕ → ℕ → ℝ) (r : ℕ) : th d φ r r = 0 := by simp [th]

/-- rank coefficient of the reverse linear term (both positive summands). -/
noncomputable def g2 (d : ℕ) (φ : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ Finset.range d, (th d φ r s ^ 2 + th d φ s r ^ 2)

noncomputable def G2 (d : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ := ∑ r ∈ Finset.range d, |g2 d φ r|

noncomputable def Th2 (d : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, th d φ r s ^ 2

/-- the reverse constant `R₁ = dsum φ / DD` and slope `R₂ = dsum (φ² (α_r+α_s-1)) / DD`. -/
noncomputable def R1 (d : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ := dsum d φ / DD d

noncomputable def R2 (d : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ :=
  dsum d (fun r s => φ r s ^ 2 * (al d r + al d s - 1)) / DD d

theorem g2_bound (d : ℕ) (φ : ℕ → ℕ → ℝ) (r : ℕ) : |g2 d φ r| ≤ G2 d φ := by
  by_cases h : r < d
  · exact Finset.single_le_sum (f := fun r => |g2 d φ r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr h)
  · have h0 : g2 d φ r = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [th, h]
    rw [h0, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem th_sum (d : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, th d φ r s = dsum d φ := by
  unfold dsum
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hr hs
  by_cases h : r = s
  · simp [th, h]
  · simp [th, h, hr, hs]

theorem cg2 (d : ℕ) (φ : ℕ → ℕ → ℝ) :
    cg (g2 d φ) d - Th2 d φ = DD d * R2 d φ := by
  have hc : cg (g2 d φ) d = ∑ r ∈ Finset.range d, g2 d φ r * al d r := by
    have := cg_closed (g2 d φ) d
    rw [← eq_div_iff (P3_pos d).ne'] at this
    rw [this, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by unfold al; ring
  have hc2 : ∑ r ∈ Finset.range d, g2 d φ r * al d r =
      ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, th d φ r s ^ 2 * (al d r + al d s) := by
    simp only [g2, Finset.sum_mul, add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  by_cases hd : DD d = 0
  · -- degenerate `d ≤ 1`: everything is zero
    have hR : DD d * R2 d φ = 0 := by rw [hd, zero_mul]
    rw [hR, hc, hc2, Th2, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_range] at hr hs
    have : r = s := by
      unfold DD at hd
      rcases mul_eq_zero.mp hd with h | h
      · have : d = 0 := by exact_mod_cast h
        omega
      · have : (d : ℝ) = 1 := by linarith
        have : d = 1 := by exact_mod_cast this
        omega
    simp [th, this]
  · have hR : DD d * R2 d φ = dsum d (fun r s => φ r s ^ 2 * (al d r + al d s - 1)) := by
      unfold R2; field_simp
    rw [hR, hc, hc2, Th2, ← Finset.sum_sub_distrib]
    unfold dsum
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hr hs
    by_cases h : r = s
    · simp [th, h]
    · simp only [th, hr, hs, h, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
      ring

theorem sum_offDiag_lin2 {d : ℕ} (φ : ℕ → ℕ → ℝ) (S : Finset ℕ) (hS : S.card = d) (a : ℕ → ℝ) :
    ∑ x ∈ S.offDiag, th d φ (rk S x.1) (rk S x.2) ^ 2 * (a x.1 + a x.2) =
      ∑ p ∈ S, g2 d φ (rk S p) * a p := by
  rw [offDiag_sum_eq S (fun x => th d φ (rk S x.1) (rk S x.2) ^ 2 * (a x.1 + a x.2))
    (fun i => by simp [th_diag])]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun p q => th d φ (rk S p) (rk S q) ^ 2 * a q)]
  have h1 : ∀ p ∈ S, ∑ q ∈ S, th d φ (rk S p) (rk S q) ^ 2 * a p =
      a p * ∑ s ∈ Finset.range d, th d φ (rk S p) s ^ 2 := by
    intro p _
    rw [← Finset.sum_mul, Erdos41D4.sum_rk S (fun s => th d φ (rk S p) s ^ 2), hS]; ring
  have h2 : ∀ q ∈ S, ∑ p ∈ S, th d φ (rk S p) (rk S q) ^ 2 * a q =
      a q * ∑ s ∈ Finset.range d, th d φ s (rk S q) ^ 2 := by
    intro q _
    rw [← Finset.sum_mul, Erdos41D4.sum_rk S (fun s => th d φ s (rk S q) ^ 2), hS]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [g2, Finset.sum_add_distrib]; ring

/-- **Reverse row lemma.** For the top rank `k`, rank slopes `φ_rs ∈ [0, 1/u]`, scale `c ≥ 0` with
`c a_k ≤ k³`, the reverse tangents `τ = c φ/k³` averaged over all `d`-subsets give
`w_k λ/DD · (2 c k³ dsum φ + c² (U_{g2}(k,d) - Th2 · a_k)) ≤ Σ_{ordered i ≠ j < k} hλ(a_i+a_j-a_k)`. -/
theorem rev_row (a : ℕ → ℝ) {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k) (hk4 : 4 ≤ k)
    {u lm V c : ℝ} (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm) (hlmu : lm * (1 + 2 * u) ≤ u ^ 2)
    (hc : 0 ≤ c) (hφ0 : ∀ r s, 0 ≤ φ r s) (hφu : ∀ r s, φ r s * u ≤ 1)
    (hs : ∀ x ∈ (Finset.Ico 1 k).offDiag, a x.1 + a x.2 - a k ≤ a k)
    (hak : c * a k ≤ (k : ℝ) ^ 3) (hV : 2 * lm * c ≤ V * u) :
    w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k))
      ≤ ∑ x ∈ (Finset.Ico 1 k).offDiag, hl lm V (a x.1 + a x.2 - a k) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  obtain ⟨hr0, hr1⟩ := row_factor (m + 3) hk4
  set J : ℝ := ((m + 3 : ℕ) : ℝ) with hJ
  set ρ := J ^ 6 * w (m + 3) / ((J - 1) * (J - 2)) with hρ
  set X := J ^ 3 with hX
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; push_cast; linarith
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hJ1
  have hX0 : 0 < X := by linarith
  have hV0 : 0 ≤ V := by
    have : 0 ≤ V * u := le_trans (by positivity) hV
    exact nonneg_of_mul_nonneg_left this hu
  set T := Finset.Ico 1 (m + 3) with hTdef
  have hTc : T.card = m + 2 := by simp [hTdef]
  have hmix := Erdos41D4.pair_mixture T e (fun p => hl lm V (a p.1 + a p.2 - a (m + 3)))
  rw [hTc, show m + 2 - 2 = m by omega] at hmix
  have hc2 : (0 : ℝ) < (m.choose e : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc4 : (0 : ℝ) < ((m + 2).choose (e + 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hD := DD_pos hd
  have hterm : ∀ S ∈ T.powersetCard (e + 2), ∀ x ∈ S.offDiag,
      ρ * (lm * (2 * (c * th (e + 2) φ (rk S x.1) (rk S x.2) / X)
        + (c * th (e + 2) φ (rk S x.1) (rk S x.2) / X) ^ 2 * (a x.1 + a x.2 - a (m + 3))))
        ≤ hl lm V (a x.1 + a x.2 - a (m + 3)) := by
    intro S hS x hx
    rw [Finset.mem_powersetCard] at hS
    have hxT : x ∈ T.offDiag := by
      rw [Finset.mem_offDiag] at hx ⊢; exact ⟨hS.1 hx.1, hS.1 hx.2.1, hx.2.2⟩
    set q := th (e + 2) φ (rk S x.1) (rk S x.2) with hq
    have hq0 : 0 ≤ q := by
      simp only [hq, th]; split_ifs
      · exact hφ0 _ _
      · exact le_rfl
    have hqu : q * u ≤ 1 := by
      simp only [hq, th]; split_ifs
      · exact hφu _ _
      · simp
    have hτ0 : 0 ≤ c * q / X := by positivity
    have ht := rev_tangent (V := V) (τ := c * q / X) (s := a x.1 + a x.2 - a (m + 3)) hu hlm hlmu
      hτ0
      (fun hpos => by
        have h1 := hs x hxT
        have e1 : c * q / X * u * (a x.1 + a x.2 - a (m + 3)) =
            (c * (a x.1 + a x.2 - a (m + 3))) * (q * u) / X := by ring
        rw [e1, div_le_one hX0]
        have hcs : 0 ≤ c * (a x.1 + a x.2 - a (m + 3)) := mul_nonneg hc hpos.le
        calc (c * (a x.1 + a x.2 - a (m + 3))) * (q * u)
            ≤ c * (a x.1 + a x.2 - a (m + 3)) * 1 := mul_le_mul_of_nonneg_left hqu hcs
          _ ≤ c * a (m + 3) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hc
          _ ≤ X := hak)
      (fun _ => by
        have h1 : 2 * lm * c * q * u ≤ 2 * lm * c := by
          have : 0 ≤ 2 * lm * c := by positivity
          nlinarith
        have h2 : 2 * lm * c * q ≤ V := by
          by_contra hcon
          push Not at hcon
          nlinarith
        have h3 : 2 * lm * (c * q / X) ≤ 2 * lm * c * q := by
          rw [show 2 * lm * (c * q / X) = 2 * lm * c * q / X by ring]
          exact div_le_self (by positivity) hX1
        linarith)
    have hh := hl_nonneg (s := a x.1 + a x.2 - a (m + 3)) hlm hV0
    calc _ ≤ ρ * hl lm V (a x.1 + a x.2 - a (m + 3)) := mul_le_mul_of_nonneg_left ht hr0
      _ ≤ _ := mul_le_of_le_one_left hh hr1
  have hS : ∀ S ∈ T.powersetCard (e + 2),
      ρ * lm / X ^ 2 * (2 * X * c * dsum (e + 2) φ
        + c ^ 2 * (∑ p ∈ S, g2 (e + 2) φ (rk S p) * a p) - c ^ 2 * a (m + 3) * Th2 (e + 2) φ)
      ≤ ∑ x ∈ S.offDiag, hl lm V (a x.1 + a x.2 - a (m + 3)) := by
    intro S hSm
    have hcard := (Finset.mem_powersetCard.mp hSm).2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (hterm S hSm))
    have e1 : ∀ x ∈ S.offDiag,
        ρ * (lm * (2 * (c * th (e + 2) φ (rk S x.1) (rk S x.2) / X)
          + (c * th (e + 2) φ (rk S x.1) (rk S x.2) / X) ^ 2 * (a x.1 + a x.2 - a (m + 3)))) =
        ρ * lm / X ^ 2 * (2 * X * c * th (e + 2) φ (rk S x.1) (rk S x.2)
          + c ^ 2 * (th (e + 2) φ (rk S x.1) (rk S x.2) ^ 2 * (a x.1 + a x.2))
          - c ^ 2 * a (m + 3) * th (e + 2) φ (rk S x.1) (rk S x.2) ^ 2) := by
      intro x _; field_simp; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_offDiag_lin2 φ S hcard a,
      sum_offDiag_rk S hcard (fun r s => th (e + 2) φ r s) (th_diag _ _),
      sum_offDiag_rk S hcard (fun r s => th (e + 2) φ r s ^ 2) (fun r => by simp [th_diag]),
      th_sum]
    rfl
  have hsum := Finset.sum_le_sum hS
  rw [hmix, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, ← Finset.mul_sum, Finset.card_powersetCard, hTc, nsmul_eq_mul,
    nsmul_eq_mul] at hsum
  have hN : ∑ S ∈ T.powersetCard (e + 2), ∑ p ∈ S, g2 (e + 2) φ (rk S p) * a p =
      N a (g2 (e + 2) φ) (m + 3) (e + 2) := rfl
  rw [hN] at hsum
  have hU : U a (g2 (e + 2) φ) (m + 3) (e + 2) =
      N a (g2 (e + 2) φ) (m + 3) (e + 2) / ((m + 2).choose (e + 2) : ℝ) := by simp [U]
  rw [hU]
  set NN := N a (g2 (e + 2) φ) (m + 3) (e + 2)
  have hrat := choose_ratio e m
  have hJ1' : J - 1 = (m : ℝ) + 2 := by rw [hJ]; push_cast; ring
  have hJ2 : J - 2 = (m : ℝ) + 1 := by rw [hJ]; push_cast; ring
  rw [hJ1', hJ2] at hρ
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hc2]
  refine le_trans (le_of_eq ?_) hsum
  have hc4e : ((m + 2).choose (e + 2) : ℝ) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose e : ℝ) / DD (e + 2) := by
    rw [eq_div_iff hD.ne']; linarith
  rw [hρ, hc4e, show J ^ 6 = X ^ 2 by rw [hX]; ring]
  have := hD.ne'
  have := hc2.ne'
  have := hX0.ne'
  field_simp
  ring

/-! ## accumulation, single marginal coefficient, ceiling -/

theorem R_sum (A : Set ℕ) (M : ℕ) (lm V : ℝ) :
    ∑ x ∈ R M, hl lm V ((rv A x : ℤ) : ℝ) = ∑ k ∈ Finset.Icc 1 M,
      (∑ p ∈ (Finset.Ico 1 k).offDiag,
        hl lm V ((rank A p.1 : ℝ) + rank A p.2 - rank A k)) / 2 := by
  rw [R, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eq_div_iff two_ne_zero, mul_two]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 k).offDiag (fun p => p.1 < p.2)]
  have e1 : ∀ p : ℕ × ℕ, hl lm V ((rv A ⟨k, p⟩ : ℤ) : ℝ) =
      hl lm V ((rank A p.1 : ℝ) + rank A p.2 - rank A k) := by
    intro p; simp only [rv]; push_cast; rfl
  congr 1
  · exact Finset.sum_congr rfl fun p _ => e1 p
  · refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Ico] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Ico] at hp ⊢
      omega
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rw [e1]; congr 1; ring

/-- forward ledger, before packing. -/
theorem fwd_acc {A : Set ℕ} (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) (t : ℝ) {L M : ℕ} (hdL : d + 1 ≤ L) (hL4 : 4 ≤ L) (hLM : L ≤ M) :
    ∑ j ∈ Finset.Icc L M, w j * (2 * (t * B d) * (j : ℝ) ^ 3 - t ^ 2 * B d * (rank A j : ℝ))
      ≤ ∑ x ∈ T M, ((sv A x : ℤ) : ℝ)⁻¹
        + d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G d t) / DD d := by
  set a : ℕ → ℝ := fun i => (rank A i : ℝ) with ha
  have hD := DD_pos hd
  have hpos : ∀ j ∈ Finset.Icc L M, ∀ p ∈ (Finset.Ico 1 j).offDiag, 0 < a p.1 + a j - a p.2 := by
    intro j hj p hp
    have hm : (⟨j, p⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ T M := by
      rw [Finset.mem_offDiag, Finset.mem_Ico, Finset.mem_Ico] at hp
      rw [mem_T]; simp only
      rw [Finset.mem_Icc] at hj
      exact ⟨⟨by omega, hj.2⟩, hp.1, hp.2.1, hp.2.2⟩
    have h2 := (sv_bounds hA hm).1
    have : (0 : ℝ) < ((sv A ⟨j, p⟩ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < sv A ⟨j, p⟩)
    simpa [sv, a] using this
  have hrow : ∀ j ∈ Finset.Icc L M,
      w j * (2 * (t * B d) * (j : ℝ) ^ 3 - Lam2 d t / DD d * a j - U a (g d t) j d / DD d)
        ≤ ∑ b ∈ (Finset.Ico 1 j).offDiag, ((sv A ⟨j, b⟩ : ℤ) : ℝ)⁻¹ := by
    intro j hj
    have hjL := (Finset.mem_Icc.mp hj).1
    have h1 := row_lower a hd (hdL.trans hjL) (hL4.trans hjL) t (hpos j hj)
    have h2 := rad_add_ang_le_rem a hd (hdL.trans hjL) t (hpos j hj)
    have h4 := Rad_nonneg (a := a) (j := j) hd t (Nat.cast_nonneg _)
    have h5 := Ang_nonneg (a := a) (j := j) hd (hpos j hj)
    have hw : 0 ≤ w j * (j : ℝ) ^ 6 := mul_nonneg (w_pos j (by omega)).le (by positivity)
    have h3 := mul_nonneg hw ((add_nonneg h4 h5).trans h2)
    refine (by linarith : _ ≤ _).trans (h1.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)))
    simp only [sv, a]; push_cast; ring_nf
  have hup : ∑ j ∈ Finset.Icc L M,
      w j * (2 * (t * B d) * (j : ℝ) ^ 3 - Lam2 d t / DD d * a j - U a (g d t) j d / DD d)
        ≤ ∑ x ∈ T M, ((sv A x : ℤ) : ℝ)⁻¹ := by
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [T, Finset.sum_sigma]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢; omega) (fun j hj _ => Finset.sum_nonneg fun b hb => ?_)
    have hm : (⟨j, b⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ T M := by
      rw [T, Finset.mem_sigma]; exact ⟨hj, hb⟩
    have h2 := (sv_bounds hA hm).1
    have : (0 : ℝ) < ((sv A ⟨j, b⟩ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < sv A ⟨j, b⟩)
    positivity
  have ha0 : ∀ p, 0 ≤ a p := fun p => Nat.cast_nonneg _
  have hmono : ∀ p q, 1 ≤ p → p ≤ q → a p ≤ a q := fun p q hp hpq => by
    show (rank A p : ℝ) ≤ rank A q; exact_mod_cast rank_le hA hp hpq
  have hmarg := (abs_le.mp (Erdos41D4.common_marginal_loc a (g d t) (G := G d t) (A := a M)
    (AL := a L) (L := L) (M := M) (g_bound d t)
    (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p M h1 h2)
    (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p L h1 h2.le) (by omega) hLM d
    hdL)).2
  have hsplit : ∑ j ∈ Finset.Icc L M,
      w j * (2 * (t * B d) * (j : ℝ) ^ 3 - Lam2 d t / DD d * a j - U a (g d t) j d / DD d) =
      ∑ j ∈ Finset.Icc L M, w j * (2 * (t * B d) * (j : ℝ) ^ 3 - t ^ 2 * B d * a j)
        - (∑ j ∈ Finset.Icc L M, w j * U a (g d t) j d
            - cg (g d t) d * ∑ j ∈ Finset.Icc L M, w j * a j) / DD d := by
    have hk : t ^ 2 * B d = (Lam2 d t + cg (g d t) d) / DD d := by
      rw [key_id hd t]; field_simp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk]; field_simp; ring
  rw [hsplit] at hup
  have hm2 := div_le_div_of_nonneg_right hmarg hD.le
  linarith

/-- reverse ledger, before packing; the unordered-pair factor `1/2` is included. -/
theorem rev_acc {A : Set ℕ} (hA : A.Infinite) {d : ℕ} (hd : 2 ≤ d) {u lm V c : ℝ}
    (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm) (hlmu : lm * (1 + 2 * u) ≤ u ^ 2)
    (hc : 0 ≤ c) (hφ0 : ∀ r s, 0 ≤ φ r s) (hφu : ∀ r s, φ r s * u ≤ 1) (hV0 : 0 ≤ V)
    (hV : 2 * lm * c ≤ V * u) {L M : ℕ} (hdL : d + 1 ≤ L) (hL4 : 4 ≤ L) (hLM : L ≤ M)
    (hceil : ∀ j ≥ L, c * (rank A j : ℝ) ≤ (j : ℝ) ^ 3) :
    ∑ j ∈ Finset.Icc L M, w j * (lm * c * R1 d φ * (j : ℝ) ^ 3
        + lm * c ^ 2 * R2 d φ / 2 * (rank A j : ℝ))
      ≤ ∑ x ∈ R M, hl lm V ((rv A x : ℤ) : ℝ)
        + lm * c ^ 2 / (2 * DD d) *
          (d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G2 d φ)) := by
  set a : ℕ → ℝ := fun i => (rank A i : ℝ) with ha
  have hD := DD_pos hd
  have ha0 : ∀ p, 0 ≤ a p := fun p => Nat.cast_nonneg _
  have hmono : ∀ p q, 1 ≤ p → p ≤ q → a p ≤ a q := fun p q hp hpq => by
    show (rank A p : ℝ) ≤ rank A q; exact_mod_cast rank_le hA hp hpq
  have hrow : ∀ k ∈ Finset.Icc L M, w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k)) / 2
      ≤ (∑ x ∈ (Finset.Ico 1 k).offDiag, hl lm V (a x.1 + a x.2 - a k)) / 2 := by
    intro k hk
    have hkL := (Finset.mem_Icc.mp hk).1
    refine div_le_div_of_nonneg_right (rev_row a hd (hdL.trans hkL) (hL4.trans hkL) φ hu hlm hlmu
      hc hφ0 hφu ?_ (hceil k hkL) hV) (by norm_num)
    intro x hx
    rw [Finset.mem_offDiag, Finset.mem_Ico, Finset.mem_Ico] at hx
    have h1 := hmono x.1 k hx.1.1 hx.1.2.le
    have h2 := hmono x.2 k hx.2.1.1 hx.2.1.2.le
    linarith
  have hup : ∑ k ∈ Finset.Icc L M, w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k)) / 2
      ≤ ∑ x ∈ R M, hl lm V ((rv A x : ℤ) : ℝ) := by
    rw [R_sum]
    refine (Finset.sum_le_sum hrow).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j _ _ => div_nonneg (Finset.sum_nonneg fun b _ => hl_nonneg hlm hV0) (by norm_num))
  have hmarg := (abs_le.mp (Erdos41D4.common_marginal_loc a (g2 d φ) (G := G2 d φ) (A := a M)
    (AL := a L) (L := L) (M := M) (g2_bound d φ)
    (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p M h1 h2)
    (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p L h1 h2.le) (by omega) hLM d
    hdL)).1
  have hsplit : ∑ k ∈ Finset.Icc L M, w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k)) / 2 =
      ∑ j ∈ Finset.Icc L M, w j * (lm * c * R1 d φ * (j : ℝ) ^ 3 + lm * c ^ 2 * R2 d φ / 2 * a j)
        + lm * c ^ 2 / (2 * DD d) * (∑ j ∈ Finset.Icc L M, w j * U a (g2 d φ) j d
            - cg (g2 d φ) d * ∑ j ∈ Finset.Icc L M, w j * a j) := by
    have hk : R2 d φ = (cg (g2 d φ) d - Th2 d φ) / DD d := by
      rw [cg2]; field_simp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk, R1]; field_simp; ring
  rw [hsplit] at hup
  have hco : 0 ≤ lm * c ^ 2 / (2 * DD d) := by positivity
  have hm2 := mul_le_mul_of_nonneg_left hmarg hco
  rw [mul_neg] at hm2
  linarith

/-- **Combined ceiling theorem.** One marginal coefficient `c² (λ R₂/2 - B_d)`, checked to be
`≤ 0` before the ceiling is used. Budget: `3` for all positive outputs, `3λ` for negative ones. -/
theorem rev_ceiling_ge {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) {u lm : ℝ} (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hφ0 : ∀ r s, 0 ≤ φ r s) (hφu : ∀ r s, φ r s * u ≤ 1)
    (hmc : lm * R2 d φ / 2 ≤ B d)
    {C : ℝ} (hC : 0 < C) {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    B d + lm * (R1 d φ + R2 d φ / 2) ≤ 3 * (1 + lm) * C := by
  by_contra hlt
  push Not at hlt
  set E := B d + lm * (R1 d φ + R2 d φ / 2) with hE
  have hE0 : 0 < E := lt_trans (by positivity) hlt
  have hD := DD_pos hd
  set c := C⁻¹ with hcd
  have hc0 : 0 < c := inv_pos.mpr hC
  have hcC : c * C = 1 := inv_mul_cancel₀ hC.ne'
  set V := 2 * lm * c / u with hVd
  have hV0 : 0 ≤ V := by positivity
  have hV : 2 * lm * c ≤ V * u := by rw [hVd, div_mul_cancel₀ _ hu.ne']
  set L := j₀ + d + 4 with hLdef
  have hL1 : 1 ≤ L := by omega
  set K₁ := ((L : ℝ) + 3) * w L * rank A L with hK1
  set Kf := d * ((C + K₁) * G d c) / DD d with hKf
  set Kr := lm * c ^ 2 / (2 * DD d) * (d * ((C + K₁) * G2 d φ)) with hKr
  have hG : 0 ≤ G d c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hG2 : 0 ≤ G2 d φ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set K := (1 + Real.log (2 * C)) + lm * (1 + Real.log C) + V + Kf + Kr + c * E * (L + 12) with hK
  set γ := c * E - 3 * (1 + lm) with hγd
  have hγ : 0 < γ := by
    rw [hγd, sub_pos]
    have := mul_lt_mul_of_pos_left hlt hc0
    calc 3 * (1 + lm) = c * (3 * (1 + lm) * C) := by linear_combination (-3 * (1 + lm)) * hcC
      _ < c * E := this
  obtain ⟨M, hM1, hM2⟩ := ((hsum_tendsto.eventually_ge_atTop ((|K| + 1) / γ)).and
    (eventually_ge_atTop L)).exists
  have hM : 1 ≤ M := by omega
  have hrM := (rank_mem hA M).2
  have hceilM := hceil M (by omega)
  have hf := fwd_acc hA hd c (L := L) (M := M) (by omega) (by omega) hM2
  have hr := rev_acc hA hd φ hu hlm hlmu hc0.le hφ0 hφu hV0 hV (L := L) (M := M) (by omega)
    (by omega) hM2 (fun j hj => by
      have h1 := mul_le_mul_of_nonneg_left (hceil j (by omega)).le hc0.le
      calc _ ≤ _ := h1
        _ = (j : ℝ) ^ 3 := by rw [← mul_assoc, hcC, one_mul])
  have hp := packing_rev h3 hA M hlm hV0
  have hup1 : hsum (2 * rank A M) ≤ 3 * hsum M + (1 + Real.log (2 * C)) :=
    hsum_cubic (by omega) hM (by positivity) (by push_cast; nlinarith)
  have hup2 : hsum (rank A M) ≤ 3 * hsum M + (1 + Real.log C) :=
    hsum_cubic (by omega) hM hC hceilM.le
  have hup2' := mul_le_mul_of_nonneg_left hup2 hlm
  have hend : (M : ℝ) * w M * rank A M ≤ C := by
    have hMw : 0 ≤ (M : ℝ) * w M := mul_nonneg (Nat.cast_nonneg _) (w_pos M hM).le
    have h1 := M_w_le M hM
    have h2 : (M : ℝ) * w M * rank A M ≤ (M : ℝ) * w M * (C * (M : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hceilM.le hMw
    nlinarith
  have hEf : d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G d c) / DD d
      ≤ Kf := by
    rw [hKf, ← hK1]; gcongr
  have hEr : lm * c ^ 2 / (2 * DD d) *
      (d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G2 d φ)) ≤ Kr := by
    rw [hKr, ← hK1]; gcongr
  have hmain : c * E * (hsum M - L - 12) ≤
      ∑ j ∈ Finset.Icc L M, w j * (2 * (c * B d) * (j : ℝ) ^ 3 - c ^ 2 * B d * (rank A j : ℝ))
      + ∑ j ∈ Finset.Icc L M, w j * (lm * c * R1 d φ * (j : ℝ) ^ 3
        + lm * c ^ 2 * R2 d φ / 2 * (rank A j : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (sum_cube_w_ge M L hL1) (mul_pos hc0 hE0).le).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := hL1.trans (Finset.mem_Icc.mp hj).1
    have hcj := hceil j (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hB : 0 ≤ c ^ 2 * (B d - lm * R2 d φ / 2) := mul_nonneg (sq_nonneg _) (by linarith)
    have key := mul_le_mul_of_nonneg_left hcj.le (mul_nonneg (w_pos j hj1).le hB)
    have e : w j * (c ^ 2 * (B d - lm * R2 d φ / 2)) * (C * (j : ℝ) ^ 3) =
        w j * c * (B d - lm * R2 d φ / 2) * (j : ℝ) ^ 3 := by
      linear_combination (w j * c * (B d - lm * R2 d φ / 2) * (j : ℝ) ^ 3) * hcC
    rw [e] at key
    rw [hE]
    linarith
  rw [div_le_iff₀ hγ] at hM1
  have hfin : γ * hsum M ≤ K := by
    rw [hγd, hK]
    linarith
  linarith [le_abs_self K]

/-- **End-to-end bound from any admissible reverse slope table.** -/
theorem liminf_le_rev (A : Set ℕ) (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) {u lm b : ℝ} (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hφ0 : ∀ r s, 0 ≤ φ r s) (hφu : ∀ r s, φ r s * u ≤ 1)
    (hmc : lm * R2 d φ / 2 ≤ B d) (hb : 0 < b)
    (hE : b * (1 + lm) ≤ B d + lm * (R1 d φ + R2 d φ / 2)) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (3 / b : ℝ) ^ (1/3 : ℝ) :=
  liminf_le_of_ceiling hA hb fun C hC _ hceil => by
    have h := hE.trans (rev_ceiling_ge h3 hA hd φ hu hlm hlmu hφ0 hφu hmc hC hceil)
    have h1 : 0 < 1 + lm := by linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon h1]

end Erdos41Reverse
