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
import Erdos41Marginal

/-!
# Erdős #41, iteration 8: d = 4 order-statistic signed packing, end-to-end
liminf |A ∩ [1,N]| / N^(1/3) ≤ (3/B4)^(1/3) < 1.379,  B4 = 3264253129543/2846986496640.
-/

open Filter Set

namespace Erdos41D4

open Erdos41ZeroBridge Erdos41Dilation Erdos41Marginal

/-! ## constants -/

noncomputable def B4 : ℝ := 3264253129543 / 2846986496640

def nn : ℕ → ℝ
  | 0 => 1
  | 1 => 4
  | 2 => 10
  | 3 => 20
  | _ => 0

/-- tangent slopes `λ_rs = (3/B4) / (1 + α_r - α_s)`, `α = (1,4,10,20)/35`; zero off `r ≠ s < 4`. -/
noncomputable def lam (r s : ℕ) : ℝ :=
  if r < 4 ∧ s < 4 ∧ r ≠ s then 3 / B4 * (35 / (35 + nn r - nn s)) else 0

noncomputable def g4 (r : ℕ) : ℝ := ∑ s ∈ Finset.range 4, (lam r s ^ 2 - lam s r ^ 2)

noncomputable def Lam2 : ℝ := ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4, lam r s ^ 2

theorem lam_diag (r : ℕ) : lam r r = 0 := by simp [lam]

theorem lam_sum : ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4, lam r s = 36 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, lam, nn, B4]; norm_num

theorem key_id : Lam2 / 12 + cg g4 4 / 12 = 9 / B4 := by
  simp only [Lam2, g4, cg, Finset.sum_range_succ, Finset.sum_range_zero, lam, nn, B4]; norm_num

theorem g4_bound (r : ℕ) : |g4 r| ≤ 60 := by
  rcases lt_or_ge r 4 with h | h
  · interval_cases r <;>
    · simp only [g4, Finset.sum_range_succ, Finset.sum_range_zero, lam, nn, B4]
      rw [abs_le]; constructor <;> norm_num
  · have : ∀ s, lam r s = 0 ∧ lam s r = 0 := fun s => by
      constructor <;> simp only [lam] <;> rw [if_neg (by omega)]
    simp [g4, this]

/-! ## ranks inside a finite set -/

theorem rk_lt {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : rk S p < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨p, hp, lt_irrefl p⟩)

theorem rk_strict {S : Finset ℕ} {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hpq : p < q) :
    rk S p < rk S q := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hpq⟩)]
  refine ⟨p, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨hp, hpq⟩
  · simp

theorem rk_injOn (S : Finset ℕ) : Set.InjOn (rk S) S := by
  intro p hp q hq h
  rcases lt_trichotomy p q with h' | h' | h'
  · exact absurd h (rk_strict hp hq h').ne
  · exact h'
  · exact absurd h (rk_strict hq hp h').ne'

theorem rk_image (S : Finset ℕ) : S.image (rk S) = Finset.range S.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (rk_lt hp)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rk_injOn S)]

theorem sum_rk (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ S, f (rk S p) = ∑ r ∈ Finset.range S.card, f r := by
  rw [← rk_image S, Finset.sum_image (rk_injOn S)]

theorem sum_offDiag_rk (S : Finset ℕ) (hS : S.card = 4) (φ : ℕ → ℕ → ℝ) (hφ : ∀ r, φ r r = 0) :
    ∑ x ∈ S.offDiag, φ (rk S x.1) (rk S x.2) =
      ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4, φ r s := by
  rw [offDiag_sum_eq S (fun x => φ (rk S x.1) (rk S x.2)) (fun i => hφ _)]
  simp only
  rw [Finset.sum_congr rfl fun p _ => sum_rk S (fun s => φ (rk S p) s), hS]
  rw [sum_rk S (fun r => ∑ s ∈ Finset.range 4, φ r s), hS]

theorem sum_offDiag_lin (S : Finset ℕ) (hS : S.card = 4) (a : ℕ → ℝ) :
    ∑ x ∈ S.offDiag, lam (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2) =
      ∑ p ∈ S, g4 (rk S p) * a p := by
  rw [offDiag_sum_eq S (fun x => lam (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2))
    (fun i => by simp)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun p q => lam (rk S p) (rk S q) ^ 2 * a q)]
  have h1 : ∀ p ∈ S, ∑ q ∈ S, lam (rk S p) (rk S q) ^ 2 * a p =
      a p * ∑ s ∈ Finset.range 4, lam (rk S p) s ^ 2 := by
    intro p _; rw [← Finset.sum_mul, sum_rk S (fun s => lam (rk S p) s ^ 2), hS]; ring
  have h2 : ∀ q ∈ S, ∑ p ∈ S, lam (rk S p) (rk S q) ^ 2 * a q =
      a q * ∑ s ∈ Finset.range 4, lam s (rk S q) ^ 2 := by
    intro q _; rw [← Finset.sum_mul, sum_rk S (fun s => lam s (rk S q) ^ 2), hS]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [g4, Finset.sum_sub_distrib]; ring

/-! ## uniform ordered-pair mixture -/

theorem pair_count (T : Finset ℕ) {p q : ℕ} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) (d : ℕ) :
    ((T.powersetCard (d + 2)).filter (fun S => p ∈ S ∧ q ∈ S)).card = (T.card - 2).choose d := by
  have hT : ((T.erase p).erase q).card = T.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩),
      Finset.card_erase_of_mem hp]; omega
  rw [← hT, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun S => (S.erase p).erase q) (fun U => insert p (insert q U))
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hS
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.1, hS.1.1 hx.2.2⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, hS.2.2⟩),
        Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
  · intro U hU
    simp only [Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_powersetCard] at hU
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq]
    have hqU : q ∉ U := fun h => by simpa using hU.1 h
    have hpU : p ∉ insert q U := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hpq, fun h => by simpa using (Finset.mem_erase.mp (hU.1 h)).2⟩
    refine ⟨⟨fun x hx => ?_, ?_⟩, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    · simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact hp
      · exact hq
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hU.1 hx)).2).2
    · rw [Finset.card_insert_eq_ite, if_neg hpU, Finset.card_insert_eq_ite, if_neg hqU, hU.2]
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hS
    simp only
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hpq, hS.2.2⟩),
      Finset.insert_erase hS.2.1]
  · intro U hU
    simp only [Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_powersetCard] at hU
    have hqU : q ∉ U := fun h => by simpa using hU.1 h
    have hpU : p ∉ insert q U := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hpq, fun h => by simpa using (Finset.mem_erase.mp (hU.1 h)).2⟩
    simp only
    rw [Finset.erase_insert hpU, Finset.erase_insert hqU]

/-- Each ordered distinct pair of `T` lies in exactly `C(|T|-2, d)` subsets of size `d+2`. -/
theorem pair_mixture (T : Finset ℕ) (d : ℕ) (h : ℕ × ℕ → ℝ) :
    ∑ S ∈ T.powersetCard (d + 2), ∑ x ∈ S.offDiag, h x =
      ((T.card - 2).choose d : ℝ) * ∑ x ∈ T.offDiag, h x := by
  rw [Finset.sum_comm' (t' := T.offDiag)
    (s' := fun x => (T.powersetCard (d + 2)).filter (fun S => x.1 ∈ S ∧ x.2 ∈ S))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_offDiag] at hx
    rw [Finset.sum_const, pair_count T hx.1 hx.2.1 hx.2.2, nsmul_eq_mul]
  · intro S x
    simp only [Finset.mem_powersetCard, Finset.mem_offDiag, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hST, hc⟩, h1, h2, h12⟩; exact ⟨⟨⟨hST, hc⟩, h1, h2⟩, hST h1, hST h2, h12⟩
    · rintro ⟨⟨⟨hST, hc⟩, h1, h2⟩, -, -, h12⟩; exact ⟨⟨hST, hc⟩, h1, h2, h12⟩

/-! ## the d = 4 row lemma -/

theorem smc : ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_succ_succ', Nat.choose_zero_succ]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := smc n k
    have ih2 := smc n (k + 1)
    rw [Nat.choose_succ_succ' (n + 1) (k + 1), Nat.choose_succ_succ' n k]
    rw [Nat.choose_succ_succ' n (k + 1)] at ih2 ⊢
    rw [Nat.choose_succ_succ' n k] at ih1
    nlinarith [ih1, ih2]

theorem choose_ratio (m : ℕ) :
    12 * ((m + 4).choose 4 : ℝ) = ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m + 2).choose 2 : ℝ) := by
  have h1 := smc (m + 3) 3
  have h2 := smc (m + 2) 2
  have e1 : ((m + 3 + 1 : ℕ) : ℝ) * ((m + 3).choose 3 : ℝ) = ((m + 4).choose 4 : ℝ) * 4 := by
    exact_mod_cast h1
  have e2 : ((m + 2 + 1 : ℕ) : ℝ) * ((m + 2).choose 2 : ℝ) = ((m + 3).choose 3 : ℝ) * 3 := by
    exact_mod_cast h2
  push_cast at e1 e2
  nlinarith [e1, e2]

theorem row_lower4 (a : ℕ → ℝ) {j : ℕ} (hj : 5 ≤ j)
    (hs : ∀ p ∈ (Finset.Ico 1 j).offDiag, 0 < a p.1 + a j - a p.2) :
    w j * (6 * (j : ℝ) ^ 3 - Lam2 / 12 * a j - U a g4 j 4 / 12)
      ≤ ∑ p ∈ (Finset.Ico 1 j).offDiag, (a p.1 + a j - a p.2)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 5 := ⟨j - 5, by omega⟩
  have hx5 : (5 : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast hj
  obtain ⟨hr0, hr1⟩ := row_factor (m + 5) (by omega)
  set J : ℝ := ((m + 5 : ℕ) : ℝ) with hJ
  set ρ := J ^ 6 * w (m + 5) / ((J - 1) * (J - 2)) with hρ
  set X := J ^ 3 with hX
  have hX0 : 0 < X := by positivity
  set T := Finset.Ico 1 (m + 5) with hTdef
  have hTc : T.card = m + 4 := by simp [hTdef]
  have hmix := pair_mixture T 2 (fun p => (a p.1 + a (m + 5) - a p.2)⁻¹)
  rw [hTc, show m + 4 - 2 = m + 2 by omega] at hmix
  have hc2 : (0 : ℝ) < ((m + 2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc4 : (0 : ℝ) < ((m + 4).choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  -- per-subset lower bound
  have hS : ∀ S ∈ T.powersetCard (2 + 2),
      ρ / X ^ 2 * (72 * X - Lam2 * a (m + 5) - ∑ p ∈ S, g4 (rk S p) * a p) ≤
        ∑ x ∈ S.offDiag, (a x.1 + a (m + 5) - a x.2)⁻¹ := by
    intro S hSm
    rw [Finset.mem_powersetCard] at hSm
    have hS4 : S.card = 4 := hSm.2
    have hterm : ∀ x ∈ S.offDiag,
        ρ / X ^ 2 * (2 * X * lam (rk S x.1) (rk S x.2) - lam (rk S x.1) (rk S x.2) ^ 2 * a (m + 5)
          - lam (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2)) ≤ (a x.1 + a (m + 5) - a x.2)⁻¹ := by
      intro x hx
      have hxT : x ∈ T.offDiag := by
        rw [Finset.mem_offDiag] at hx ⊢; exact ⟨hSm.1 hx.1, hSm.1 hx.2.1, hx.2.2⟩
      have ht := tangent_row (lam := lam (rk S x.1) (rk S x.2)) (hs x hxT) hX0 hr0 hr1
      refine le_trans (le_of_eq ?_) ht
      field_simp; ring
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_offDiag_lin S hS4 a,
      sum_offDiag_rk S hS4 (fun r s => lam r s) lam_diag,
      sum_offDiag_rk S hS4 (fun r s => lam r s ^ 2) (fun r => by simp [lam_diag]), lam_sum]
    simp only [Lam2]; ring
  have hsum := Finset.sum_le_sum hS
  rw [hmix] at hsum
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard,
    hTc, nsmul_eq_mul] at hsum
  have hN : ∑ S ∈ T.powersetCard (2 + 2), ∑ p ∈ S, g4 (rk S p) * a p = N a g4 (m + 5) 4 := rfl
  rw [hN] at hsum
  have hU : U a g4 (m + 5) 4 = N a g4 (m + 5) 4 / ((m + 4).choose 4 : ℝ) := by
    simp [U]
  rw [hU]
  simp only [Nat.reduceAdd] at hsum
  have hsum2 : ρ / X ^ 2 * (((m + 4).choose 4 : ℝ) * (72 * X - Lam2 * a (m + 5)) - N a g4 (m + 5) 4)
      / ((m + 2).choose 2 : ℝ) ≤ ∑ x ∈ T.offDiag, (a x.1 + a (m + 5) - a x.2)⁻¹ := by
    rw [div_le_iff₀' hc2]; exact hsum
  refine le_trans (le_of_eq ?_) hsum2
  have hrat := choose_ratio m
  have hJ1 : J - 1 = (m : ℝ) + 4 := by rw [hJ]; push_cast; ring
  have hJ2 : J - 2 = (m : ℝ) + 3 := by rw [hJ]; push_cast; ring
  rw [hρ, hJ1, hJ2, hX]
  have hJ0 : J ≠ 0 := by positivity
  have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hc4' := hc4.ne'
  have hc2' := hc2.ne'
  have hcr : ((m + 4).choose 4 : ℝ) = ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m + 2).choose 2 : ℝ) / 12 := by
    rw [eq_div_iff (by norm_num)]; linarith
  rw [hcr]
  field_simp
  ring

/-! ## localized common marginal (separate endpoint bounds) -/

theorem common_marginal_loc (a g : ℕ → ℝ) {G A AL : ℝ} {L M : ℕ} (hG : ∀ r, |g r| ≤ G)
    (hA : ∀ p, 1 ≤ p → p ≤ M → |a p| ≤ A) (hAL : ∀ p, 1 ≤ p → p < L → |a p| ≤ AL)
    (hL2 : 2 ≤ L) (hLM : L ≤ M) :
    ∀ d : ℕ, d + 1 ≤ L →
      |∑ j ∈ Finset.Icc L M, w j * U a g j d - cg g d * ∑ j ∈ Finset.Icc L M, w j * a j| ≤
      d * (((M : ℝ) * w M * A + ((L : ℝ) + 3) * w L * AL) * G) := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 1 le_rfl (by omega))
  have hAL0 : 0 ≤ AL := (abs_nonneg _).trans (hAL 1 le_rfl (by omega))
  have hwM : 0 ≤ (M : ℝ) * w M := mul_nonneg (Nat.cast_nonneg _) (w_pos M (by omega)).le
  have hwL : 0 ≤ ((L : ℝ) + 3) * w L := mul_nonneg (by positivity) (w_pos L (by omega)).le
  set c := ((M : ℝ) * w M * A + ((L : ℝ) + 3) * w L * AL) * G with hc
  have hc0 : 0 ≤ c := by positivity
  intro d
  induction d with
  | zero => intro _; simp [U_zero, cg]
  | succ e ih =>
    intro hd
    have ih' := ih (by omega)
    have hlev := level_identity a g e (by omega : e + 2 ≤ L) hLM
    have hB1 := U_abs_le a g (j := M + 1) (d := e + 1) (by omega) hG
      (fun p h1 h2 => hA p h1 (by omega))
    have hB2 := U_abs_le a g (j := L) (d := e + 1) (by omega) hG
      (fun p h1 h2 => hAL p h1 h2)
    set X := ∑ j ∈ Finset.Icc L M, w j * U a g j (e + 1)
    set Y := ∑ j ∈ Finset.Icc L M, w j * U a g j e
    set Z := ∑ j ∈ Finset.Icc L M, w j * a j
    have hsplit : ∑ j ∈ Finset.Icc L M, w j * (U a g j e + g e * a j) = Y + g e * Z := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit] at hlev
    set Bd := (M : ℝ) * w M * U a g (M + 1) (e + 1) - ((L : ℝ) + 3) * w L * U a g L (e + 1)
    have hBd : |Bd| ≤ ((e : ℝ) + 1) * c := by
      have h1 : |(M : ℝ) * w M * U a g (M + 1) (e + 1)| ≤
          (M : ℝ) * w M * (((e + 1 : ℕ) : ℝ) * (G * A)) := by
        rw [abs_mul, abs_of_nonneg hwM]; exact mul_le_mul_of_nonneg_left hB1 hwM
      have h2 : |((L : ℝ) + 3) * w L * U a g L (e + 1)| ≤
          ((L : ℝ) + 3) * w L * (((e + 1 : ℕ) : ℝ) * (G * AL)) := by
        rw [abs_mul, abs_of_nonneg hwL]; exact mul_le_mul_of_nonneg_left hB2 hwL
      calc |Bd| ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add h1 h2
        _ = ((e : ℝ) + 1) * c := by rw [hc]; push_cast; ring
    have he4 : (0 : ℝ) < (e : ℝ) + 4 := by positivity
    have hX : X - cg g (e + 1) * Z =
        (((e : ℝ) + 1) * (Y - cg g e * Z) - Bd) / ((e : ℝ) + 4) := by
      rw [eq_div_iff he4.ne']
      simp only [cg]
      field_simp
      linarith
    rw [hX, abs_div, abs_of_pos he4, div_le_iff₀ he4]
    have hab : |((e : ℝ) + 1) * (Y - cg g e * Z) - Bd| ≤
        ((e : ℝ) + 1) * (e * c) + ((e : ℝ) + 1) * c := by
      calc _ ≤ |((e : ℝ) + 1) * (Y - cg g e * Z)| + |Bd| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 1)]
          exact add_le_add (mul_le_mul_of_nonneg_left ih' (by positivity)) hBd
    push_cast
    nlinarith

/-! ## end-to-end -/

/-- An eventual ceiling `a_j < C j³` forces `3 ≤ (9/B4) C`. -/
theorem d4_C_ge {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {C : ℝ}
    (hC : 0 < C) {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    3 ≤ 9 / B4 * C := by
  by_contra hlt
  push Not at hlt
  set a : ℕ → ℝ := fun i => (rank A i : ℝ) with ha
  set L := j₀ + 5 with hLdef
  have hL5 : 5 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  set β := 6 - 9 / B4 * C with hβ
  have hβ3 : 3 < β := by simp only [β]; linarith
  set K₁ := ((L : ℝ) + 3) * w L * a L
  set κ := 1 + Real.log (2 * C)
  set Bd := κ + β * (L + 12) + 20 * (C + K₁)
  obtain ⟨M, hM1, hM2⟩ := ((hsum_tendsto.eventually_ge_atTop ((|Bd| + 1) / (β - 3))).and
    (eventually_ge_atTop L)).exists
  set h := hsum M
  have hM : 1 ≤ M := by omega
  have hS := packing h3 hA M
  have hrM := (rank_mem hA M).2
  have hceilM := hceil M (by omega)
  have hup : hsum (2 * rank A M) ≤ 3 * h + κ :=
    hsum_cubic (by omega) hM (by positivity) (by push_cast; nlinarith)
  have hrow : ∀ j ∈ Finset.Icc L M,
      w j * (6 * (j : ℝ) ^ 3 - Lam2 / 12 * a j - U a g4 j 4 / 12)
        ≤ ∑ b ∈ (Finset.Ico 1 j).offDiag, ((sv A ⟨j, b⟩ : ℤ) : ℝ)⁻¹ := by
    intro j hj
    have hj5 : 5 ≤ j := hL5.trans (Finset.mem_Icc.mp hj).1
    have := row_lower4 a hj5 (fun p hp => by
      have hm : (⟨j, p⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ T M := by
        rw [Finset.mem_offDiag, Finset.mem_Ico, Finset.mem_Ico] at hp
        rw [mem_T]; simp only
        exact ⟨⟨by omega, (Finset.mem_Icc.mp hj).2⟩, hp.1, hp.2.1, hp.2.2⟩
      have h2 := (sv_bounds hA hm).1
      have : (0 : ℝ) < ((sv A ⟨j, p⟩ : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < sv A ⟨j, p⟩)
      simpa [sv, a] using this)
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    simp only [sv, a]; push_cast; ring_nf
  have hlow1 : ∑ j ∈ Finset.Icc L M,
      w j * (6 * (j : ℝ) ^ 3 - Lam2 / 12 * a j - U a g4 j 4 / 12)
        ≤ ∑ x ∈ T M, ((sv A x : ℤ) : ℝ)⁻¹ := by
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [T, Finset.sum_sigma]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢; omega) (fun j hj _ => Finset.sum_nonneg fun b hb => ?_)
    have hm : (⟨j, b⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ T M := by
      rw [T, Finset.mem_sigma]; exact ⟨hj, hb⟩
    have h2 := (sv_bounds hA hm).1
    have : (0 : ℝ) < ((sv A ⟨j, b⟩ : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < sv A ⟨j, b⟩)
    positivity
  -- localized marginal
  have ha0 : ∀ p, 0 ≤ a p := fun p => Nat.cast_nonneg _
  have hmono : ∀ p q, 1 ≤ p → p ≤ q → a p ≤ a q := fun p q hp hpq => by
    show (rank A p : ℝ) ≤ rank A q; exact_mod_cast rank_le hA hp hpq
  have hmarg := common_marginal_loc a g4 (G := 60) (A := a M) (AL := a L) (L := L) (M := M)
    g4_bound (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p M h1 h2)
    (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p L h1 h2.le) (by omega) hM2 4
    (by omega)
  have hmarg' : ∑ j ∈ Finset.Icc L M, w j * U a g4 j 4 - cg g4 4 * ∑ j ∈ Finset.Icc L M, w j * a j ≤
      ((4 : ℕ) : ℝ) * (((M : ℝ) * w M * a M + ((L : ℝ) + 3) * w L * a L) * 60) := (abs_le.mp hmarg).2
  have hsplit : ∑ j ∈ Finset.Icc L M, w j * (6 * (j : ℝ) ^ 3 - Lam2 / 12 * a j - U a g4 j 4 / 12) =
      ∑ j ∈ Finset.Icc L M, w j * (6 * (j : ℝ) ^ 3 - 9 / B4 * a j)
        - (∑ j ∈ Finset.Icc L M, w j * U a g4 j 4 - cg g4 4 * ∑ j ∈ Finset.Icc L M, w j * a j) / 12 := by
    have hk := key_id
    have e : ∀ j ∈ Finset.Icc L M, w j * (6 * (j : ℝ) ^ 3 - Lam2 / 12 * a j - U a g4 j 4 / 12) =
        w j * (6 * (j : ℝ) ^ 3 - 9 / B4 * a j) - (w j * U a g4 j 4 - cg g4 4 * (w j * a j)) / 12 := by
      intro j _; rw [← hk]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hmain : β * (h - L - 12) ≤ ∑ j ∈ Finset.Icc L M, w j * (6 * (j : ℝ) ^ 3 - 9 / B4 * a j) := by
    have h1 := sum_cube_w_ge M L hL1
    have h2 : ∑ j ∈ Finset.Icc L M, β * ((j : ℝ) ^ 3 * w j) ≤
        ∑ j ∈ Finset.Icc L M, w j * (6 * (j : ℝ) ^ 3 - 9 / B4 * a j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := hL1.trans (Finset.mem_Icc.mp hj).1
      have hw := w_pos j hj1
      have hc := hceil j (by have := (Finset.mem_Icc.mp hj).1; omega)
      have hB : 0 < 9 / B4 := by unfold B4; norm_num
      have key := mul_le_mul_of_nonneg_left hc.le (mul_nonneg hw.le hB.le)
      simp only [β, a]
      nlinarith [key]
    rw [← Finset.mul_sum] at h2
    nlinarith
  have hend : (M : ℝ) * w M * a M ≤ C := by
    have hMw : 0 ≤ (M : ℝ) * w M := mul_nonneg (Nat.cast_nonneg _) (w_pos M hM).le
    have h1 := M_w_le M hM
    have h2 : (M : ℝ) * w M * a M ≤ (M : ℝ) * w M * (C * (M : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hceilM.le hMw
    nlinarith
  have hE : ((4 : ℕ) : ℝ) * (((M : ℝ) * w M * a M + ((L : ℝ) + 3) * w L * a L) * 60) / 12 ≤
      20 * (C + K₁) := by
    simp only [K₁]; push_cast; nlinarith
  have hfin : β * (h - L - 12) - 20 * (C + K₁) ≤ 3 * h + κ := by
    have hpk := hS.trans hup
    rw [hsplit] at hlow1
    have s1 := hlow1.trans hpk
    have t1 := div_le_div_of_nonneg_right hmarg' (by norm_num : (0:ℝ) ≤ 12)
    have t2 := t1.trans hE
    linarith [hmain, s1, t2]
  have hb : (|Bd| + 1) / (β - 3) ≤ h := hM1
  have hβ0 : 0 < β - 3 := by linarith
  rw [div_le_iff₀ hβ0] at hb
  have := le_abs_self Bd
  simp only [Bd] at this
  nlinarith

/-- **End-to-end (d = 4).** `liminf |A ∩ [1,N]| / N^(1/3) ≤ (3/B4)^(1/3)`. -/
theorem erdos_41_liminf_le_cbrt_d4 (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (3 / B4 : ℝ) ^ (1/3 : ℝ) := by
  have hB : (0 : ℝ) < B4 := by unfold B4; norm_num
  refine liminf_le_of_trials (Real.rpow_nonneg (by positivity) _) fun c hc0 hc => ?_
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (eventual_cubic h_infinite hc0 hc)
  have h1 := d4_C_ge h_triple h_infinite (C := (c ^ 3)⁻¹) (by positivity) hj₀
  have hc3 : c ^ 3 ≤ 3 / B4 := by
    have : 0 < c ^ 3 := by positivity
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hB]
    nlinarith
  by_contra hgt
  push Not at hgt
  have h3 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
  have h4 : ((3 / B4 : ℝ) ^ (1/3 : ℝ)) ^ 3 = 3 / B4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  linarith

/-- Rational corollary: `liminf < 1379/1000`. -/
theorem erdos_41_liminf_lt_1379 (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < 1379 / 1000 := by
  have hB : (0 : ℝ) < 3 / B4 := by unfold B4; norm_num
  refine (erdos_41_liminf_le_cbrt_d4 A h_triple h_infinite).trans_lt ?_
  by_contra hge
  push Not at hge
  have h3 := pow_le_pow_left₀ (by positivity) hge 3
  have h4 : ((3 / B4 : ℝ) ^ (1/3 : ℝ)) ^ 3 = 3 / B4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
  rw [h4] at h3
  unfold B4 at h3
  norm_num at h3

end Erdos41D4
