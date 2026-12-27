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
import Erdos41ZeroBridge

/-!
# Erdős #41: finite rising-factorial dilation and the bound liminf ≤ (273/100)^(1/3)

Extends `Erdos41ZeroBridge` (it reuses `rank`, `T`, `sv`, `packing`, `hsum_cubic`, `eventual_cubic`, `liminf_le_of_trials`).
The weights are `w_j = 1/(j(j+1)(j+2)(j+3))` with signed square tangents
`1/s ≥ 2λ/j³ - λ²s/j⁶`, where `λ = 3 ± 9/10` according to whether `i < k`. The dilation identity
`jΔR - 3R = 3a_j/2 - 5U_j` telescopes exactly. This is a PARTIAL result and does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41Dilation

/-- sign weight on ordered pairs: `+1` if `i < k`, else `-1`. -/
noncomputable def eps (p : ℕ × ℕ) : ℝ := if p.1 < p.2 then 1 else -1

/-- prefix sum `S_j = ∑_{1 ≤ i < j} a_i`. -/
noncomputable def S (a : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.Ico 1 j, a i

/-- signed gap sum `D_j = ∑_{i ≠ k < j} ε(i,k) (a_k - a_i)` (equal to `∑ |a_i - a_k|` when `a` is monotone). -/
noncomputable def D (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ico 1 j).offDiag, eps p * (a p.2 - a p.1)

/-- `R_j = U_j - A_j/2`, `A_j = S_j/(j-1)`, `U_j = D_j/((j-1)(j-2))`. -/
noncomputable def R (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  D a j / (((j : ℝ) - 1) * ((j : ℝ) - 2)) - S a j / (2 * ((j : ℝ) - 1))

/-- rising-factorial weight `w_j = 1/(j(j+1)(j+2)(j+3))`. -/
noncomputable def w (j : ℕ) : ℝ := ((j : ℝ) * (j + 1) * (j + 2) * (j + 3))⁻¹

theorem offDiag_sum_eq (s : Finset ℕ) (g : ℕ × ℕ → ℝ) (hg : ∀ i, g (i, i) = 0) :
    ∑ p ∈ s.offDiag, g p = ∑ i ∈ s, ∑ k ∈ s, g (i, k) := by
  rw [← Finset.sum_product (f := g), ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag s)]
  have : ∑ p ∈ s.diag, g p = 0 := Finset.sum_eq_zero fun p hp => by
    rw [Finset.mem_diag] at hp
    obtain ⟨x, y⟩ := p
    simp only at hp
    rw [← hp.2]; exact hg x
  rw [this, zero_add]

theorem offDiag_swap_sum (s : Finset ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ p ∈ s.offDiag, g p.swap = ∑ p ∈ s.offDiag, g p := by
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

theorem sum_eps (s : Finset ℕ) : ∑ p ∈ s.offDiag, eps p = 0 := by
  have h := offDiag_swap_sum s eps
  have h2 : ∑ p ∈ s.offDiag, eps p.swap = - ∑ p ∈ s.offDiag, eps p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_offDiag] at hp
    obtain ⟨x, y⟩ := p
    simp only [eps, Prod.swap_prod_mk] at hp ⊢
    rcases lt_trichotomy x y with h | h | h
    · simp [h, not_lt.mpr h.le]
    · exact absurd h hp.2.2
    · simp [h, not_lt.mpr h.le]
  linarith

theorem sum_antisym (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ s.offDiag, (f p.1 - f p.2) = 0 := by
  have h := offDiag_swap_sum s (fun p => f p.1 - f p.2)
  simp only [Prod.fst_swap, Prod.snd_swap] at h
  have h2 : ∑ p ∈ s.offDiag, (f p.2 - f p.1) = - ∑ p ∈ s.offDiag, (f p.1 - f p.2) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

theorem card_offDiag (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Ico 1 j).offDiag.card : ℕ) : ℝ) = ((j : ℝ) - 1) * ((j : ℝ) - 2) := by
  rw [Finset.offDiag_card, Nat.card_Ico]
  have e : (j - 1) * (j - 1) - (j - 1) + (j - 1) = (j - 1) * (j - 1) :=
    Nat.sub_add_cancel (Nat.le_mul_self _)
  have := congrArg (fun n : ℕ => (n : ℝ)) e
  push_cast [Nat.cast_sub hj] at this
  linarith

theorem S_succ (a : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) : S a (j + 1) = S a j + a j := by
  unfold S; rw [Finset.sum_Ico_succ_top hj]

theorem D_eq (a : ℕ → ℝ) (j : ℕ) :
    D a j = ∑ i ∈ Finset.Ico 1 j, ∑ k ∈ Finset.Ico 1 j, eps (i, k) * (a k - a i) :=
  offDiag_sum_eq _ (fun p => eps p * (a p.2 - a p.1)) (fun i => by simp)

theorem D_succ (a : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    D a (j + 1) = D a j + 2 * (((j : ℝ) - 1) * a j - S a j) := by
  rw [D_eq, D_eq, Finset.sum_Ico_succ_top hj]
  have h1 : ∀ i ∈ Finset.Ico 1 j, ∑ k ∈ Finset.Ico 1 (j + 1), eps (i, k) * (a k - a i) =
      ∑ k ∈ Finset.Ico 1 j, eps (i, k) * (a k - a i) + (a j - a i) := by
    intro i hi
    rw [Finset.sum_Ico_succ_top hj]
    have : i < j := (Finset.mem_Ico.mp hi).2
    simp [eps, this]
  have h2 : ∑ k ∈ Finset.Ico 1 (j + 1), eps (j, k) * (a k - a j) =
      ∑ k ∈ Finset.Ico 1 j, (a j - a k) := by
    rw [Finset.sum_Ico_succ_top hj]
    simp only [sub_self, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : ¬ j < k := not_lt.mpr (Finset.mem_Ico.mp hk).2.le
    simp [eps, this]
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_add_distrib]
  have h3 : ∑ i ∈ Finset.Ico 1 j, (a j - a i) = ((j : ℝ) - 1) * a j - S a j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, S]
    push_cast [Nat.cast_sub hj]; ring
  rw [h3]; ring

/-- the dilation identity `j ΔR - 3R = 3a_j/2 - 5U_j`. -/
theorem R_step (a : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j) :
    (j : ℝ) * (R a (j + 1) - R a j) - 3 * R a j =
      3 / 2 * a j - 5 * (D a j / (((j : ℝ) - 1) * ((j : ℝ) - 2))) := by
  have h1 : 1 ≤ j := by omega
  unfold R
  rw [D_succ a h1, S_succ a h1]
  have hx : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have e1 : (j : ℝ) - 1 ≠ 0 := by linarith
  have e2 : (j : ℝ) - 2 ≠ 0 := by linarith
  have e3 : (j : ℝ) ≠ 0 := by linarith
  rw [show ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) by push_cast; ring,
    show ((j + 1 : ℕ) : ℝ) - 2 = (j : ℝ) - 1 by push_cast; ring]
  field_simp
  ring

/-- finite rising-factorial telescoping (summation by parts). -/
theorem telescope (f : ℕ → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ M, L ≤ M → ∑ j ∈ Finset.Icc L M, w j * ((j : ℝ) * (f (j + 1) - f j) - 3 * f j) =
      (M : ℝ) * w M * f (M + 1) - ((L : ℝ) + 3) * w L * f L := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp; ring
  | succ M hLM ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hL.trans hLM
    have key : (M : ℝ) * w M = ((M : ℝ) + 1 + 3) * w (M + 1) := by
      simp only [w]; push_cast; field_simp; ring
    push_cast
    rw [key]; ring

theorem tangent_row {s lam rho x : ℝ} (hs : 0 < s) (hx : 0 < x) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) :
    rho * (2 * lam / x - lam ^ 2 * s / x ^ 2) ≤ s⁻¹ := by
  have ht : 2 * lam / x - lam ^ 2 * s / x ^ 2 ≤ s⁻¹ := by
    have : 0 ≤ (x - lam * s) ^ 2 / (s * x ^ 2) := by positivity
    have e : (x - lam * s) ^ 2 / (s * x ^ 2) = s⁻¹ - (2 * lam / x - lam ^ 2 * s / x ^ 2) := by
      field_simp; ring
    linarith
  rcases le_or_gt 0 (2 * lam / x - lam ^ 2 * s / x ^ 2) with hp | hn
  · nlinarith
  · have : 0 < s⁻¹ := inv_pos.mpr hs
    nlinarith

theorem w_pos (j : ℕ) (hj : 1 ≤ j) : 0 < w j := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold w; positivity

theorem row_factor (j : ℕ) (hj : 4 ≤ j) :
    0 ≤ (j : ℝ) ^ 6 * w j / (((j : ℝ) - 1) * ((j : ℝ) - 2)) ∧
      (j : ℝ) ^ 6 * w j / (((j : ℝ) - 1) * ((j : ℝ) - 2)) ≤ 1 := by
  have hx : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hw := w_pos j (by omega)
  have hd : 0 < ((j : ℝ) - 1) * ((j : ℝ) - 2) := by nlinarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hd]
  unfold w
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((j : ℝ) ^ 2), sq_nonneg ((j:ℝ) - 4), mul_pos (by linarith : (0:ℝ) < j - 3) (by linarith : (0:ℝ) < j),
    pow_pos (by linarith : (0:ℝ) < j) 3, pow_pos (by linarith : (0:ℝ) < j) 4, pow_pos (by linarith : (0:ℝ) < j) 5]

theorem cube_w_ge (j : ℕ) (hj : 1 ≤ j) : (j : ℝ)⁻¹ - 6 * ((j : ℝ) ^ 2)⁻¹ ≤ (j : ℝ) ^ 3 * w j := by
  have hx : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold w
  rw [show (j : ℝ)⁻¹ - 6 * ((j : ℝ) ^ 2)⁻¹ = ((j : ℝ) - 6) / (j : ℝ) ^ 2 by field_simp]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by linarith : (0:ℝ) < j) 2, pow_pos (by linarith : (0:ℝ) < j) 3]

theorem M_w_le (M : ℕ) (hM : 1 ≤ M) : (M : ℝ) * w M * (M : ℝ) ^ 3 ≤ 1 := by
  have hx : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold w
  rw [show (M : ℝ) * ((M : ℝ) * (M + 1) * (M + 2) * (M + 3))⁻¹ * (M : ℝ) ^ 3 =
    (M : ℝ) ^ 4 / ((M : ℝ) * (M + 1) * (M + 2) * (M + 3)) by field_simp]
  rw [div_le_one (by positivity)]
  nlinarith [pow_pos (by linarith : (0:ℝ) < M) 2, pow_pos (by linarith : (0:ℝ) < M) 3]

/-- Row lemma: for `j ≥ 4`, signed tangents with `λ = 3 + (9/10)ε` and row factor `ρ ∈ [0,1]`. -/
theorem row_lower (a : ℕ → ℝ) {j : ℕ} (hj : 4 ≤ j)
    (hs : ∀ p ∈ (Finset.Ico 1 j).offDiag, 0 < a p.1 + a j - a p.2) :
    w j * (6 * (j : ℝ) ^ 3 - 981 / 100 * a j + 27 / 5 * (D a j / (((j : ℝ) - 1) * ((j : ℝ) - 2))))
      ≤ ∑ p ∈ (Finset.Ico 1 j).offDiag, (a p.1 + a j - a p.2)⁻¹ := by
  have hx : (4 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨hr0, hr1⟩ := row_factor j hj
  set ρ := (j : ℝ) ^ 6 * w j / (((j : ℝ) - 1) * ((j : ℝ) - 2)) with hρ
  set x := (j : ℝ) ^ 3 with hxdef
  have hx0 : 0 < x := by positivity
  have hstep : ∀ p ∈ (Finset.Ico 1 j).offDiag,
      ρ / x ^ 2 * ((6 * x - 981 / 100 * a j) + (9 / 5 * x - 27 / 5 * a j) * eps p
        - 981 / 100 * (a p.1 - a p.2) + 27 / 5 * (eps p * (a p.2 - a p.1)))
        ≤ (a p.1 + a j - a p.2)⁻¹ := by
    intro p hp
    have ht := tangent_row (lam := 3 + 9 / 10 * eps p) (hs p hp) hx0 hr0 hr1
    have he : eps p = 1 ∨ eps p = -1 := by unfold eps; split_ifs <;> simp
    have e : ρ / x ^ 2 * ((6 * x - 981 / 100 * a j) + (9 / 5 * x - 27 / 5 * a j) * eps p
        - 981 / 100 * (a p.1 - a p.2) + 27 / 5 * (eps p * (a p.2 - a p.1))) =
        ρ * (2 * (3 + 9 / 10 * eps p) / x - (3 + 9 / 10 * eps p) ^ 2 *
          (a p.1 + a j - a p.2) / x ^ 2) := by
      rcases he with h | h <;> rw [h] <;> field_simp <;> ring
    rw [e]; exact ht
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hstep)
  rw [← Finset.mul_sum]
  have e : ∀ p ∈ (Finset.Ico 1 j).offDiag,
      (6 * x - 981 / 100 * a j) + (9 / 5 * x - 27 / 5 * a j) * eps p
        - 981 / 100 * (a p.1 - a p.2) + 27 / 5 * (eps p * (a p.2 - a p.1)) =
      (6 * x - 981 / 100 * a j) + (9 / 5 * x - 27 / 5 * a j) * eps p
        + (-(981 / 100)) * (a p.1 - a p.2) + 27 / 5 * (eps p * (a p.2 - a p.1)) := by
    intros; ring
  have hD : ∑ p ∈ (Finset.Ico 1 j).offDiag, eps p * (a p.2 - a p.1) = D a j := rfl
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_eps, sum_antisym, hD, nsmul_eq_mul, card_offDiag j (by omega), hρ, hxdef]
  have e1 : (j : ℝ) - 1 ≠ 0 := by linarith
  have e2 : (j : ℝ) - 2 ≠ 0 := by linarith
  have e3 : (j : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem hsum_split (M L : ℕ) : Erdos41ZeroBridge.hsum M ≤ L + ∑ j ∈ Finset.Icc L M, (j : ℝ)⁻¹ := by
  unfold Erdos41ZeroBridge.hsum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (· < L)]
  have h1 : ∑ j ∈ (Finset.Icc 1 M).filter (· < L), (j : ℝ)⁻¹ ≤ L := by
    calc _ ≤ ∑ j ∈ (Finset.Icc 1 M).filter (· < L), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          exact inv_le_one_of_one_le₀ (by exact_mod_cast this)
      _ = (((Finset.Icc 1 M).filter (· < L)).card : ℝ) := by simp
      _ ≤ L := by
          have : ((Finset.Icc 1 M).filter (· < L)).card ≤ (Finset.range L).card :=
            Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          rw [Finset.card_range] at this; exact_mod_cast this
  have h2 : ∑ j ∈ (Finset.Icc 1 M).filter (fun j => ¬ j < L), (j : ℝ)⁻¹ ≤
      ∑ j ∈ Finset.Icc L M, (j : ℝ)⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hj ⊢; omega
  linarith

theorem sum_cube_w_ge (M L : ℕ) (hL : 1 ≤ L) :
    Erdos41ZeroBridge.hsum M - L - 12 ≤ ∑ j ∈ Finset.Icc L M, (j : ℝ) ^ 3 * w j := by
  have h1 : ∑ j ∈ Finset.Icc L M, ((j : ℝ)⁻¹ - 6 * ((j : ℝ) ^ 2)⁻¹) ≤
      ∑ j ∈ Finset.Icc L M, (j : ℝ) ^ 3 * w j :=
    Finset.sum_le_sum fun j hj => cube_w_ge j (hL.trans (Finset.mem_Icc.mp hj).1)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have h2 : ∑ j ∈ Finset.Icc L M, ((j : ℝ) ^ 2)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ => by positivity)
  have h3 := Erdos41ZeroBridge.sum_inv_sq_le_two M
  have h4 := hsum_split M L
  linarith

open Erdos41ZeroBridge in
/-- Upper endpoint: `R_{M+1} ≤ a_M` when `0 ≤ a_i ≤ a_M` on `[1, M]`. -/
theorem R_succ_le (a : ℕ → ℝ) {M : ℕ} (hM : 2 ≤ M) (h0 : ∀ i, 1 ≤ i → i ≤ M → 0 ≤ a i)
    (h1 : ∀ i, 1 ≤ i → i ≤ M → a i ≤ a M) : R a (M + 1) ≤ a M := by
  have hx : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hS : 0 ≤ S a (M + 1) := Finset.sum_nonneg fun i hi => by
    have := Finset.mem_Ico.mp hi; exact h0 i this.1 (by omega)
  have hD : D a (M + 1) ≤ (((M + 1 : ℕ) : ℝ) - 1) * (((M + 1 : ℕ) : ℝ) - 2) * a M := by
    rw [← card_offDiag (M + 1) (by omega)]
    unfold D
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mem_offDiag, Finset.mem_Ico, Finset.mem_Ico] at hp
    have a1 := h0 p.1 hp.1.1 (by omega); have a2 := h0 p.2 hp.2.1.1 (by omega)
    have b1 := h1 p.1 hp.1.1 (by omega); have b2 := h1 p.2 hp.2.1.1 (by omega)
    unfold eps; split_ifs <;> linarith
  unfold R
  have hc : (0 : ℝ) < (((M + 1 : ℕ) : ℝ) - 1) * (((M + 1 : ℕ) : ℝ) - 2) := by
    push_cast; nlinarith
  have h2 : D a (M + 1) / ((((M + 1 : ℕ) : ℝ) - 1) * (((M + 1 : ℕ) : ℝ) - 2)) ≤ a M := by
    rw [div_le_iff₀ hc]; linarith
  have h3 : 0 ≤ S a (M + 1) / (2 * (((M + 1 : ℕ) : ℝ) - 1)) := by
    apply div_nonneg hS; push_cast; linarith
  linarith

open Erdos41ZeroBridge in
/-- Main finite-to-asymptotic step: an eventual ceiling `a_j < C j³` forces `3 ≤ (819/100) C`. -/
theorem dilation_C_ge {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {C : ℝ}
    (hC : 0 < C) {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    3 ≤ 819 / 100 * C := by
  by_contra hlt
  push Not at hlt
  set a : ℕ → ℝ := fun i => (rank A i : ℝ) with ha
  set L := j₀ + 4 with hLdef
  have hL4 : 4 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  set β := 6 - 819 / 100 * C with hβ
  have hβ3 : 3 < β := by simp only [β]; linarith
  set K₁ := 27 / 25 * (((L : ℝ) + 3) * w L * R a L)
  set κ := 1 + Real.log (2 * C)
  set Bd := κ + β * (L + 12) + 27 / 25 * C - K₁
  obtain ⟨M, hM1, hM2⟩ := ((hsum_tendsto.eventually_ge_atTop ((|Bd| + 1) / (β - 3))).and
    (eventually_ge_atTop L)).exists
  set h := hsum M
  have hM : 1 ≤ M := by omega
  -- packing upper bound
  have hS := packing h3 hA M
  have hrM := (rank_mem hA M).2
  have hceilM := hceil M (by omega)
  have hup : hsum (2 * rank A M) ≤ 3 * h + κ :=
    hsum_cubic (by omega) hM (by positivity) (by push_cast; nlinarith)
  -- lower bound: drop rows j < L, then apply the row lemma
  have hrow : ∀ j ∈ Finset.Icc L M,
      w j * (6 * (j : ℝ) ^ 3 - 981 / 100 * a j + 27 / 5 * (D a j / (((j : ℝ) - 1) * ((j : ℝ) - 2))))
        ≤ ∑ b ∈ (Finset.Ico 1 j).offDiag, ((sv A ⟨j, b⟩ : ℤ) : ℝ)⁻¹ := by
    intro j hj
    have hj4 : 4 ≤ j := hL4.trans (Finset.mem_Icc.mp hj).1
    have := row_lower a hj4 (fun p hp => by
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
      w j * (6 * (j : ℝ) ^ 3 - 981 / 100 * a j + 27 / 5 * (D a j / (((j : ℝ) - 1) * ((j : ℝ) - 2))))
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
  -- rewrite each row via the dilation identity
  have hid : ∀ j ∈ Finset.Icc L M,
      w j * (6 * (j : ℝ) ^ 3 - 981 / 100 * a j + 27 / 5 * (D a j / (((j : ℝ) - 1) * ((j : ℝ) - 2))))
        = w j * (6 * (j : ℝ) ^ 3 - 819 / 100 * a j)
          - 27 / 25 * (w j * ((j : ℝ) * (R a (j + 1) - R a j) - 3 * R a j)) := by
    intro j hj
    rw [R_step a (by have := (Finset.mem_Icc.mp hj).1; omega)]; ring
  rw [Finset.sum_congr rfl hid, Finset.sum_sub_distrib, ← Finset.mul_sum,
    telescope (R a) hL1 M hM2] at hlow1
  -- main term
  have hmain : β * (h - L - 12) ≤ ∑ j ∈ Finset.Icc L M, w j * (6 * (j : ℝ) ^ 3 - 819 / 100 * a j) := by
    have h1 := sum_cube_w_ge M L hL1
    have h2 : ∑ j ∈ Finset.Icc L M, β * ((j : ℝ) ^ 3 * w j) ≤
        ∑ j ∈ Finset.Icc L M, w j * (6 * (j : ℝ) ^ 3 - 819 / 100 * a j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := hL1.trans (Finset.mem_Icc.mp hj).1
      have hw := w_pos j hj1
      have hc := hceil j (by have := (Finset.mem_Icc.mp hj).1; omega)
      simp only [β, a]
      nlinarith
    rw [← Finset.mul_sum] at h2
    nlinarith
  -- upper endpoint
  have hend : (M : ℝ) * w M * R a (M + 1) ≤ C := by
    have hR := R_succ_le a (M := M) (by omega) (fun i _ _ => Nat.cast_nonneg _)
      (fun i hi hiM => by show (rank A i : ℝ) ≤ rank A M; exact_mod_cast rank_le hA hi hiM)
    have hMw : 0 ≤ (M : ℝ) * w M := mul_nonneg (Nat.cast_nonneg _) (w_pos M hM).le
    have h1 := M_w_le M hM
    have h2 : (M : ℝ) * w M * R a (M + 1) ≤ (M : ℝ) * w M * (C * (M : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (hR.trans hceilM.le) hMw
    nlinarith
  have hfin : β * (h - L - 12) - 27 / 25 * C + K₁ ≤ 3 * h + κ := by
    have := hS.trans hup
    simp only [K₁]
    nlinarith
  have hb : (|Bd| + 1) / (β - 3) ≤ h := hM1
  have hβ0 : 0 < β - 3 := by linarith
  rw [div_le_iff₀ hβ0] at hb
  have := le_abs_self Bd
  simp only [Bd] at this
  nlinarith

open Erdos41ZeroBridge in
/-- **Kernel-checked partial result.** Every infinite multiset B₃ set satisfies
`liminf |A ∩ [1,N]| / N^(1/3) ≤ (273/100)^(1/3)`, with the exact liminf expression of `erdos_41`. -/
theorem erdos_41_liminf_le_cbrt_273 (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (273 / 100 : ℝ) ^ (1/3 : ℝ) := by
  refine liminf_le_of_trials (Real.rpow_nonneg (by norm_num) _) fun c hc0 hc => ?_
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (eventual_cubic h_infinite hc0 hc)
  have h1 := dilation_C_ge h_triple h_infinite (C := (c ^ 3)⁻¹) (by positivity) hj₀
  have hc3 : c ^ 3 ≤ 273 / 100 := by
    have : 0 < c ^ 3 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ this] at h1
    linarith
  by_contra hgt
  push Not at hgt
  have h3 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
  have h4 : ((273 / 100 : ℝ) ^ (1/3 : ℝ)) ^ 3 = 273 / 100 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

/-- Rational corollary: `liminf < 1398/1000`. -/
theorem erdos_41_liminf_lt_1398 (A : Set ℕ) (h_triple : Erdos41ZeroBridge.NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < 1398 / 1000 := by
  refine (erdos_41_liminf_le_cbrt_273 A h_triple h_infinite).trans_lt ?_
  by_contra hge
  push Not at hge
  have h3 := pow_le_pow_left₀ (by positivity) hge 3
  have h4 : ((273 / 100 : ℝ) ^ (1/3 : ℝ)) ^ 3 = 273 / 100 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h4] at h3
  norm_num at h3

end Erdos41Dilation
