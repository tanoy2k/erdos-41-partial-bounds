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

/-!
# Erdős #41: a fully kernel-checked liminf bound (zero analytic bridge)

From the FormalConjectures hypothesis `NtupleCondition A 3` and `A.Infinite`, prove
`liminf |A ∩ [1,N]| / N^(1/3) ≤ 3^(1/3)`. The statement keeps the exact `liminf` expression
of `formal-conjecture.lean`. It is a PARTIAL result and does not settle `erdos_41`.
Only Mathlib is imported.

Proof: assume a trial `0 < c < liminf` and put `C = c⁻³`, so eventually `a_j ≤ C j³`.
For `j ≤ M`, `1 ≤ i,k < j`, `i ≠ k`, the signed outputs `a_i + a_j - a_k ∈ [2, 2 a_M]` are injective,
so `∑ 1/s ≤ H(2 a_M)`. Apply Cauchy–Schwarz with weights `j⁻³`. The `a_i` and `a_k` contributions
cancel exactly under the swap `(i,k) ↦ (k,i)`, so `(H_M - 6)² ≤ (3 H_M + κ)(C H_M + K₀)`.
Letting `H_M → ∞` gives `3C ≥ 1`.
-/

open Filter Set

namespace Erdos41ZeroBridge

/-- Verbatim copy of `Erdos41.NtupleCondition` from `formal-conjecture.lean`. -/
def NtupleCondition {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

/-! ## Ranks -/

/-- positive part of `A` (the counting function starts at 1). -/
def P (A : Set ℕ) (x : ℕ) : Prop := x ∈ A ∧ 1 ≤ x

theorem P_infinite {A : Set ℕ} (hA : A.Infinite) : (Set.ofPred (P A)).Infinite := by
  refine (hA.sdiff (Set.finite_singleton 0)).mono ?_
  rintro x ⟨hx, h0⟩
  exact ⟨hx, Nat.one_le_iff_ne_zero.mpr h0⟩

/-- 1-based rank: `rank A j = a_j` for `j ≥ 1`. -/
noncomputable def rank (A : Set ℕ) (j : ℕ) : ℕ := Nat.nth (P A) (j - 1)

theorem rank_mem {A : Set ℕ} (hA : A.Infinite) (j : ℕ) : rank A j ∈ A ∧ 1 ≤ rank A j :=
  Nat.nth_mem_of_infinite (P_infinite hA) (j - 1)

theorem rank_lt {A : Set ℕ} (hA : A.Infinite) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    rank A i < rank A j :=
  Nat.nth_strictMono (P_infinite hA) (by omega)

theorem rank_le {A : Set ℕ} (hA : A.Infinite) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    rank A i ≤ rank A j := by
  rcases hij.lt_or_eq with h | h
  · exact (rank_lt hA hi h).le
  · rw [h]

theorem rank_inj {A : Set ℕ} (hA : A.Infinite) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : rank A i = rank A j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (rank_lt hA hi hij).ne
  · exact hij
  · exact absurd h (rank_lt hA hj hij).ne'

open Classical in
theorem ncard_eq_count (A : Set ℕ) (N : ℕ) :
    (A ∩ Icc 1 N).ncard = Nat.count (P A) (N + 1) := by
  have h : A ∩ Icc 1 N = (((Finset.range (N + 1)).filter (P A) : Finset ℕ) : Set ℕ) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, by omega⟩
  rw [h, Set.ncard_coe_finset, Nat.count_eq_card_filter_range]

theorem ncard_rank {A : Set ℕ} (hA : A.Infinite) {j : ℕ} (hj : 1 ≤ j) :
    (A ∩ Icc 1 (rank A j)).ncard = j := by
  classical
  have h : Nat.count (P A) (Nat.nth (P A) (j - 1) + 1) = j - 1 + 1 :=
    Nat.count_nth_succ (fun hf => absurd hf (P_infinite hA))
  rw [ncard_eq_count, rank, h]
  omega

theorem le_rank {A : Set ℕ} (hA : A.Infinite) (j : ℕ) : j - 1 ≤ rank A j :=
  (Nat.nth_strictMono (P_infinite hA)).id_le (j - 1)

theorem rank_tendsto {A : Set ℕ} (hA : A.Infinite) : Tendsto (rank A) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (b + 1)] with j hj
  have := le_rank hA j
  omega

theorem eventual_count {A : Set ℕ} {c : ℝ}
    (hc : c < Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ))) :
    ∀ᶠ N : ℕ in atTop, c < (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ) :=
  eventually_lt_of_lt_liminf hc
    (isBoundedUnder_of ⟨0, fun _ => div_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩)

/-- Trial `c < liminf` gives the eventual cubic ceiling `a_j < c⁻³ j³`. -/
theorem eventual_cubic {A : Set ℕ} (hA : A.Infinite) {c : ℝ} (h0 : 0 < c)
    (hc : c < Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ))) :
    ∀ᶠ j : ℕ in atTop, (rank A j : ℝ) < (c ^ 3)⁻¹ * (j : ℝ) ^ 3 := by
  filter_upwards [(rank_tendsto hA).eventually (eventual_count hc), eventually_ge_atTop 1]
    with j hj h1
  rw [ncard_rank hA h1] at hj
  have hp : (0 : ℝ) < rank A j := by exact_mod_cast (rank_mem hA j).2
  have hr : 0 < (rank A j : ℝ) ^ (1/3 : ℝ) := Real.rpow_pos_of_pos hp _
  have h2 := (lt_div_iff₀ hr).mp hj
  have h3 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 3 ≠ 0)
  have h4 : ((rank A j : ℝ) ^ (1/3 : ℝ)) ^ 3 = rank A j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
  rw [mul_pow, h4] at h3
  rw [inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  linarith

theorem liminf_le_of_trials {A : Set ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ c : ℝ, 0 < c → c < Filter.atTop.liminf
      (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) → c ≤ Q) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤ Q := by
  by_contra hn
  push Not at hn
  obtain ⟨c, h1, h2⟩ := exists_between hn
  exact absurd (h c (hQ.trans_lt h1) h2) (not_le.mpr h1)

/-! ## Harmonic sums -/

/-- `H_n = ∑_{k=1}^n 1/k` as a real number. -/
noncomputable def hsum (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹

theorem hsum_eq (n : ℕ) : hsum n = ((harmonic n : ℚ) : ℝ) := by
  rw [hsum, harmonic_eq_sum_Icc]; push_cast; rfl

theorem hsum_tendsto : Tendsto hsum atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) (fun n => ?_)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [hsum_eq]; exact log_add_one_le_harmonic n

theorem hsum_le (n : ℕ) : hsum n ≤ 1 + Real.log n := by
  rw [hsum_eq]; exact harmonic_le_one_add_log n

theorem log_le_hsum (n : ℕ) (hn : 1 ≤ n) : Real.log n ≤ hsum n := by
  rw [hsum_eq]
  refine le_trans (Real.log_le_log (by exact_mod_cast hn) ?_) (log_add_one_le_harmonic n)
  push_cast; linarith

/-- `H_n ≤ 3 H_M + 1 + log K` whenever `n ≤ K M³`. -/
theorem hsum_cubic {n M : ℕ} {K : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 0 < K)
    (h : (n : ℝ) ≤ K * (M : ℝ) ^ 3) :
    hsum n ≤ 3 * hsum M + (1 + Real.log K) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_le_log hn' h
  rw [Real.log_mul hK.ne' (by positivity), Real.log_pow] at h1
  have h2 := hsum_le n
  have h3 := log_le_hsum M hM
  push_cast at h1
  linarith

theorem sum_inv_sq_le_two (M : ℕ) : ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (M + 1)
  have e : Finset.Ioo 0 (M + 1) = Finset.Icc 1 M := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [e] at h
  simpa using h

/-- Injective positive outputs in `[1,n]` have reciprocal sum at most `H_n`. -/
theorem int_harmonic_packing {α : Type*} (s : Finset α) (f : α → ℤ) (n : ℕ)
    (hf : Set.InjOn f (↑s : Set α)) (hb : ∀ a ∈ s, 1 ≤ f a ∧ f a ≤ (n : ℤ)) :
    (∑ a ∈ s, ((f a : ℝ))⁻¹) ≤ hsum n := by
  classical
  have hsub : s.image f ⊆ (Finset.Icc 1 n).image (fun k : ℕ => (k : ℤ)) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨(f a).toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have := (hb a ha).1; omega
    · have := (hb a ha).2; omega
    · have := (hb a ha).1; omega
  have h1 : (∑ a ∈ s, ((f a : ℝ))⁻¹) = ∑ z ∈ s.image f, ((z : ℝ))⁻¹ :=
    (Finset.sum_image (f := fun z : ℤ => ((z : ℝ))⁻¹)
      (fun _ ha _ hb' hab => hf ha hb' hab)).symm
  have h2 : (∑ z ∈ (Finset.Icc 1 n).image (fun k : ℕ => (k : ℤ)), ((z : ℝ))⁻¹) = hsum n := by
    rw [Finset.sum_image (fun _ _ _ _ h => by exact_mod_cast h)]
    simp [hsum]
  rw [h1, ← h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => ?_)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  positivity

/-! ## The ordinary triple family -/

/-- Index triples `⟨j, (i,k)⟩` with `1 ≤ j ≤ M`, `1 ≤ i,k < j`, `i ≠ k`. -/
def T (M : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.Icc 1 M).sigma (fun j => (Finset.Ico 1 j).offDiag)

theorem mem_T {M : ℕ} {x : Σ _ : ℕ, ℕ × ℕ} :
    x ∈ T M ↔ (1 ≤ x.1 ∧ x.1 ≤ M) ∧ (1 ≤ x.2.1 ∧ x.2.1 < x.1) ∧ (1 ≤ x.2.2 ∧ x.2.2 < x.1) ∧
      x.2.1 ≠ x.2.2 := by
  simp [T, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_Ico, Finset.mem_Icc]

/-- Signed output `a_i + a_j - a_k`. -/
noncomputable def sv (A : Set ℕ) (x : Σ _ : ℕ, ℕ × ℕ) : ℤ :=
  (rank A x.2.1 : ℤ) + rank A x.1 - rank A x.2.2

theorem sv_injOn {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) :
    Set.InjOn (sv A) (↑(T M) : Set (Σ _ : ℕ, ℕ × ℕ)) := by
  rintro ⟨j, i, k⟩ hx ⟨j', i', k'⟩ hy h
  rw [Finset.mem_coe, mem_T] at hx hy
  simp only at hx hy
  obtain ⟨⟨hj1, -⟩, ⟨hi1, hij⟩, ⟨hk1, hkj⟩, hik⟩ := hx
  obtain ⟨⟨hj1', -⟩, ⟨hi1', hij'⟩, ⟨hk1', hkj'⟩, hik'⟩ := hy
  simp only [sv] at h
  have r1 := rank_lt hA hi1 hij
  have r2 := rank_lt hA hk1 hkj
  have r3 : rank A k ≠ rank A i := fun e => hik (rank_inj hA hi1 hk1 e.symm)
  have r1' := rank_lt hA hi1' hij'
  have r2' := rank_lt hA hk1' hkj'
  have r3' : rank A k' ≠ rank A i' := fun e => hik' (rank_inj hA hi1' hk1' e.symm)
  set x := rank A i
  set y := rank A j
  set z := rank A k
  set x' := rank A i'
  set y' := rank A j'
  set z' := rank A k'
  have hm := h3 {x, y, z'} {x', y', z}
    (by intro a ha; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        exacts [(rank_mem hA i).1, (rank_mem hA j).1, (rank_mem hA k').1])
    (by intro a ha; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        exacts [(rank_mem hA i').1, (rank_mem hA j').1, (rank_mem hA k).1])
    (by simp) (by simp) (by simp; omega)
  have mz : z ∈ ({x, y, z'} : Multiset ℕ) := hm ▸ (by simp)
  have mx : x ∈ ({x', y', z} : Multiset ℕ) := hm ▸ (by simp)
  have my : y ∈ ({x', y', z} : Multiset ℕ) := hm ▸ (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at mz mx my
  have ex : x = x' ∧ y = y' ∧ z = z' := by omega
  have e1 := rank_inj hA hi1 hi1' ex.1
  have e2 := rank_inj hA hj1 hj1' ex.2.1
  have e3 := rank_inj hA hk1 hk1' ex.2.2
  subst e1 e2 e3
  rfl

theorem sv_bounds {A : Set ℕ} (hA : A.Infinite) {M : ℕ} {x : Σ _ : ℕ, ℕ × ℕ} (hx : x ∈ T M) :
    2 ≤ sv A x ∧ sv A x ≤ ((2 * rank A M : ℕ) : ℤ) := by
  rw [mem_T] at hx
  obtain ⟨⟨hj1, hjM⟩, ⟨hi1, hij⟩, ⟨hk1, hkj⟩, -⟩ := hx
  have r1 := (rank_mem hA x.2.1).2
  have r2 := rank_lt hA hk1 hkj
  have r3 := rank_le hA hi1 (hij.le.trans hjM)
  have r4 := rank_le hA hj1 hjM
  simp only [sv]
  push_cast
  omega

/-- Finite signed harmonic packing for the ordinary family. -/
theorem packing {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) (M : ℕ) :
    ∑ x ∈ T M, ((sv A x : ℝ))⁻¹ ≤ hsum (2 * rank A M) :=
  int_harmonic_packing (T M) (sv A) _ (sv_injOn h3 hA M)
    (fun _ hx => ⟨by linarith [(sv_bounds hA hx).1], (sv_bounds hA hx).2⟩)

/-! ## Exact symmetric cancellation -/

theorem offDiag_antisym (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ s.offDiag, (f p.1 - f p.2) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at ha ⊢
    exact ⟨ha.2.1, ha.1, Ne.symm ha.2.2⟩
  · intro a ha
    simp only [Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at ha ⊢
    exact ⟨ha.2.1, ha.1, Ne.symm ha.2.2⟩
  · intro a _; simp
  · intro a _; simp
  · intro a _; simp

theorem card_offDiag_Ico (j : ℕ) (hj : 1 ≤ j) :
    ((j : ℝ) ^ 2 - 3 * j ≤ ((Finset.Ico 1 j).offDiag.card : ℝ)) ∧
      (((Finset.Ico 1 j).offDiag.card : ℝ) ≤ (j : ℝ) ^ 2) := by
  rw [Finset.offDiag_card, Nat.card_Ico]
  have e : (j - 1) * (j - 1) - (j - 1) + (j - 1) = (j - 1) * (j - 1) :=
    Nat.sub_add_cancel (Nat.le_mul_self _)
  have e' : (((j - 1) * (j - 1) - (j - 1) : ℕ) : ℝ) = ((j : ℝ) - 1) * ((j : ℝ) - 1) - ((j : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) e
    push_cast [Nat.cast_sub hj] at this
    linarith
  rw [e']
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  constructor <;> nlinarith

/-! ## The finite inequality at scale `M` -/

/-- weight `j⁻³` -/
noncomputable def wt (x : Σ _ : ℕ, ℕ × ℕ) : ℝ := ((x.1 : ℝ) ^ 3)⁻¹

theorem sum_wt_ge (M : ℕ) : hsum M - 6 ≤ ∑ x ∈ T M, wt x := by
  rw [T, Finset.sum_sigma]
  have h : ∀ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ - 3 * ((j : ℝ) ^ 2)⁻¹ ≤
      ∑ b ∈ (Finset.Ico 1 j).offDiag, wt ⟨j, b⟩ := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
    simp only [wt, Finset.sum_const, nsmul_eq_mul]
    have := (card_offDiag_Ico j hj1).1
    have e : (j : ℝ)⁻¹ - 3 * ((j : ℝ) ^ 2)⁻¹ = ((j : ℝ) ^ 2 - 3 * j) * ((j : ℝ) ^ 3)⁻¹ := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2 := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  have h3 := sum_inv_sq_le_two M
  unfold hsum
  linarith

theorem sum_wt_sq_sv {A : Set ℕ} (M : ℕ) :
    ∑ x ∈ T M, wt x ^ 2 * (sv A x : ℝ) =
      ∑ j ∈ Finset.Icc 1 M, ((Finset.Ico 1 j).offDiag.card : ℝ) * (rank A j : ℝ) *
        ((j : ℝ) ^ 6)⁻¹ := by
  rw [T, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := offDiag_antisym (Finset.Ico 1 j) (fun n => (rank A n : ℝ))
  have : ∀ b ∈ (Finset.Ico 1 j).offDiag, wt ⟨j, b⟩ ^ 2 * (sv A ⟨j, b⟩ : ℝ) =
      ((j : ℝ) ^ 6)⁻¹ * (((rank A b.1 : ℝ) - rank A b.2) + rank A j) := by
    intro b _
    simp only [wt, sv]
    push_cast
    rw [← inv_pow, ← pow_mul]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_add_distrib, hc,
    Finset.sum_const, nsmul_eq_mul]
  ring

theorem sum_wt_sq_sv_le {A : Set ℕ} {C : ℝ} (hC : 0 < C) {j₀ : ℕ}
    (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) (M : ℕ) :
    ∑ x ∈ T M, wt x ^ 2 * (sv A x : ℝ) ≤
      C * hsum M + ∑ j ∈ Finset.range j₀, (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹ := by
  rw [sum_wt_sq_sv]
  have h : ∀ j ∈ Finset.Icc 1 M, ((Finset.Ico 1 j).offDiag.card : ℝ) * (rank A j : ℝ) *
      ((j : ℝ) ^ 6)⁻¹ ≤ C * (j : ℝ)⁻¹ +
        (if j < j₀ then (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹ else 0) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
    have hcard := (card_offDiag_Ico j hj1).2
    have hr : (0 : ℝ) ≤ rank A j := Nat.cast_nonneg _
    have h1 : ((Finset.Ico 1 j).offDiag.card : ℝ) * (rank A j : ℝ) * ((j : ℝ) ^ 6)⁻¹ ≤
        (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹ := by
      have e : (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹ = (j : ℝ) ^ 2 * (rank A j : ℝ) * ((j : ℝ) ^ 6)⁻¹ := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hr) (by positivity)
    split_ifs with hlt
    · have : 0 ≤ C * (j : ℝ)⁻¹ := by positivity
      linarith
    · have h2 := hceil j (not_lt.mp hlt)
      have h3 : (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹ ≤ C * (j : ℝ)⁻¹ := by
        rw [show C * (j : ℝ)⁻¹ = C * (j : ℝ) ^ 3 * ((j : ℝ) ^ 4)⁻¹ by field_simp]
        exact mul_le_mul_of_nonneg_right h2.le (by positivity)
      linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have : ∑ j ∈ (Finset.Icc 1 M).filter (· < j₀), (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹ ≤
      ∑ j ∈ Finset.range j₀, (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj
    simp only [Finset.mem_filter] at hj
    exact Finset.mem_range.mpr hj.2
  unfold hsum
  linarith

/-- Main finite-to-asymptotic step: an eventual ceiling `a_j < C j³` forces `1 ≤ 3C`. -/
theorem three_C_ge_one {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {C : ℝ}
    (hC : 0 < C) {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    1 ≤ 3 * C := by
  by_contra hlt
  push Not at hlt
  set K₀ := ∑ j ∈ Finset.range j₀, (rank A j : ℝ) * ((j : ℝ) ^ 4)⁻¹
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ => by positivity
  set κ := 1 + Real.log (2 * C)
  set ε := 1 - 3 * C
  have hε : 0 < ε := by simp only [ε]; linarith
  set b := 12 + 3 * K₀ + |κ| * C
  set e := |κ| * K₀
  have hb : 0 ≤ b := by positivity
  have he : 0 ≤ e := by positivity
  obtain ⟨M, hM1, hM2⟩ := ((hsum_tendsto.eventually_ge_atTop ((b + e + 1) / ε + 7)).and
    (eventually_ge_atTop (j₀ + 1))).exists
  set h := hsum M
  have hM : 1 ≤ M := by omega
  -- upper bound on the reciprocal sum
  have hS := packing h3 hA M
  have hrM := (rank_mem hA M).2
  have hceilM := hceil M (by omega)
  have hup : hsum (2 * rank A M) ≤ 3 * h + κ :=
    hsum_cubic (by omega) hM (by positivity) (by push_cast; nlinarith)
  -- Cauchy–Schwarz
  have hpos : ∀ x ∈ T M, 0 < wt x ^ 2 * (sv A x : ℝ) := by
    intro x hx
    have h1 := (mem_T.mp hx).1.1
    have hx1 : (0 : ℝ) < x.1 := by exact_mod_cast h1
    have : (0 : ℝ) < wt x := by simp only [wt]; positivity
    have : (0 : ℝ) < sv A x := by exact_mod_cast (by linarith [(sv_bounds hA hx).1] : (0:ℤ) < sv A x)
    positivity
  have hCS := Finset.sq_sum_div_le_sum_sq_div (T M) wt hpos
  have hCS' : ∑ x ∈ T M, wt x ^ 2 / (wt x ^ 2 * (sv A x : ℝ)) = ∑ x ∈ T M, ((sv A x : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have := hpos x hx
    have hw : wt x ^ 2 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at this; exact lt_irrefl _ this
    rw [div_mul_eq_div_div, div_self hw, one_div]
  rw [hCS'] at hCS
  set W := ∑ x ∈ T M, wt x
  set G := ∑ x ∈ T M, wt x ^ 2 * (sv A x : ℝ)
  set S := ∑ x ∈ T M, ((sv A x : ℝ))⁻¹
  have hW := sum_wt_ge M
  have hG := sum_wt_sq_sv_le hC hceil M
  have hh7 : (b + e + 1) / ε + 7 ≤ h := hM1
  have hW1 : 1 ≤ h - 6 := by
    have : 0 ≤ (b + e + 1) / ε := by positivity
    linarith
  have hW0 : 0 ≤ h - 6 := by linarith
  have hGpos : 0 < G := by
    by_contra hG0
    push Not at hG0
    have hle : G ≤ 0 := hG0
    have hWpos : 0 < W := by linarith
    -- G is a sum of positive terms, so G ≤ 0 forces T M = ∅ and then W = 0
    have hTe : T M = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have := Finset.sum_pos (fun y hy => hpos y hy) ⟨x, hx⟩
      linarith
    have : W = 0 := by simp only [W, hTe, Finset.sum_empty]
    linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x hx => by
    have : (0 : ℝ) < sv A x := by exact_mod_cast (by linarith [(sv_bounds hA hx).1] : (0:ℤ) < sv A x)
    positivity
  have key1 : W ^ 2 ≤ S * G := by
    rw [div_le_iff₀ hGpos] at hCS; linarith
  have key2 : S * G ≤ (3 * h + κ) * (C * h + K₀) :=
    mul_le_mul (hS.trans hup) hG hGpos.le (by linarith)
  have key3 : (h - 6) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hW0 hW 2
  have hκ := le_abs_self κ
  have hκ' := neg_abs_le κ
  have hh1 : 1 ≤ h := by
    have : 0 ≤ (b + e + 1) / ε := by positivity
    linarith
  have hεh : b + e + 1 ≤ ε * h := by
    have : (b + e + 1) / ε ≤ h := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  -- (h-6)^2 ≤ (3h+κ)(Ch+K₀) contradicts ε h ≥ b+e+1
  have hfin : ε * h ^ 2 ≤ b * h + e := by
    have hm : (h - 6) ^ 2 ≤ (3 * h + κ) * (C * h + K₀) := key3.trans (key1.trans key2)
    have t1 : κ * C * h ≤ |κ| * C * h := by
      have := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ C * h); nlinarith
    have t2 : κ * K₀ ≤ |κ| * K₀ := mul_le_mul_of_nonneg_right hκ hK₀
    simp only [ε, b, e]
    nlinarith
  have : (b + e + 1) * h ≤ ε * h ^ 2 := by nlinarith
  nlinarith

/-- **Kernel-checked partial result.** Every infinite multiset B₃ set satisfies
`liminf |A ∩ [1,N]| / N^(1/3) ≤ 3^(1/3)`, with the exact liminf of `formal-conjecture.lean`. -/
theorem erdos_41_liminf_le_cbrt_three (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (3 : ℝ) ^ (1/3 : ℝ) := by
  refine liminf_le_of_trials (Real.rpow_nonneg (by norm_num) _) fun c hc0 hc => ?_
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (eventual_cubic h_infinite hc0 hc)
  have h1 := three_C_ge_one h_triple h_infinite (C := (c ^ 3)⁻¹) (by positivity) hj₀
  have hc3 : c ^ 3 ≤ 3 := by
    have : 0 < c ^ 3 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ this] at h1
    linarith
  by_contra hgt
  push Not at hgt
  have h3 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
  have h4 : ((3 : ℝ) ^ (1/3 : ℝ)) ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

/-- Rational corollary: `liminf < 14423/10000`. -/
theorem erdos_41_liminf_lt_rational (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) <
      14423 / 10000 := by
  refine (erdos_41_liminf_le_cbrt_three A h_triple h_infinite).trans_lt ?_
  by_contra hge
  push Not at hge
  have h3 := pow_le_pow_left₀ (by norm_num) hge 3
  have h4 : ((3 : ℝ) ^ (1/3 : ℝ)) ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h4] at h3
  norm_num at h3

end Erdos41ZeroBridge
