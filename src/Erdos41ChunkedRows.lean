import Erdos41StripSound

/-!
# Erdős Problem #41: strip covers and the end-to-end threshold
A certificate supplies `chkB 0 B` and one `chkS` per strip. `Rows.of_chk` and `Rows.join` glue strips,
and `liminf_lt_of_rows` returns `liminf < p / m` from ONE inequality between naturals, for any target `tn`.
PARTIAL result tooling; it does not settle `erdos_41`.
-/

open Filter Set Erdos41ZeroBridge Erdos41Strip Erdos41StripCheck

namespace Erdos41ChunkedRows

/-- the rows with top variable in `[a, b] / 10^8` all have certified value at least `tn / 10^6 - 10⁻⁵`. -/
def Rows (tn : ℕ) (B : List Blk) (a b : ℕ) : Prop :=
  ∀ F : ℝ, F * (1 + 9 / 50) + 1 / 10 ^ 5 ≤ tn / 10 ^ 6 → ∀ f : ℝ, 0 < f → (a : ℝ) / 10 ^ 8 ≤ f →
    f ≤ (b : ℝ) / 10 ^ 8 → ∃ A φ : ℕ → ℕ → ℝ,
      Adm (10 ^ 20) (640869 / 10 ^ 6) (9 / 50) 1000 (1 / 10 ^ 5) Kb (gp B) A φ f ∧
        F * (1 + 9 / 50) ≤ Val (10 ^ 20) (9 / 50) 1000 (1 / 10 ^ 5) (gp B) A φ f

theorem Rows.of_chk {tn y lo hi : ℕ} {B : List Blk} {xs : List ℕ} (hB : chkB 0 B = true)
    (h : chkS tn y lo hi B xs = true) : Rows tn B lo hi :=
  fun _ hF _ h0 h1 h2 => good_row hB h hF h0 h1 h2

theorem Rows.join {tn a b c : ℕ} {B : List Blk} (h : Rows tn B a b) (h' : Rows tn B b c) :
    Rows tn B a c := fun F hF f h0 h1 h2 => by
  rcases le_total f ((b : ℝ) / 10 ^ 8) with q | q
  · exact h F hF f h0 h1 q
  · exact h' F hF f h0 q h2

/-- a strip certified for a target is certified for every smaller target. -/
theorem Rows.mono {tn tn' a b : ℕ} {B : List Blk} (h : Rows tn B a b) (ht : tn' ≤ tn) :
    Rows tn' B a b := fun F hF f h0 h1 h2 => by
  have : (tn' : ℝ) ≤ tn := by exact_mod_cast ht
  exact h F (hF.trans (by gcongr)) f h0 h1 h2

/-- the cubic conversion: `3 < F q³` gives `(3/F)^(1/3) < q`. -/
theorem cube_conv {F q : ℝ} (hF : 0 < F) (hq : 0 < q) (h : 3 < F * q ^ 3) :
    (3 / F) ^ (1 / 3 : ℝ) < q := by
  rw [← Real.pow_rpow_inv_natCast hq.le (show (3 : ℕ) ≠ 0 by norm_num),
    show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_lt_rpow (by positivity) (by rw [div_lt_iff₀ hF]; linarith) (by norm_num)

theorem gp_abs {B : List Blk} (hB : chkB 0 B = true) (r : ℕ) : |gp B r| ≤ 10 ^ 50 := by
  rw [abs_of_nonneg (show 0 ≤ gp B r from gb_nonneg B _)]; exact gb_le hB _

/-- **Parametric end-to-end theorem.** A full cover at real `F` gives every `q` with `3 < F q³`. -/
theorem liminf_lt_of_rows_real {tn : ℕ} {B : List Blk} (hB : chkB 0 B = true) (h : Rows tn B 0 (10 ^ 8))
    {F q : ℝ} (hF : 0 < F) (ht : F * (1 + 9 / 50) + 1 / 10 ^ 5 ≤ tn / 10 ^ 6) (hq : 0 < q)
    (hc : 3 < F * q ^ 3) (A : Set ℕ) (h3 : NtupleCondition A 3) (hA : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < q := by
  refine (strip_liminf A h3 hA (d := 10 ^ 20) (by norm_num) (u := 640869 / 10 ^ 6) (lm := 9 / 50)
    (H := 1000) (δ := 1 / 10 ^ 5) (Kb := Kb) (F := F) (gp B)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold Kb; positivity)
    (gp_abs hB) hF fun f h0 h1 => h F ht f h0 ?_ ?_).trans_lt (cube_conv hF hq hc)
  · rw [Nat.cast_zero, zero_div]; exact h0.le
  · exact h1.trans (by norm_num)

/-- **Integer form.** `F` is eliminated: one comparison of naturals decides the constant `p / m`. -/
theorem liminf_lt_of_rows {tn : ℕ} {B : List Blk} (hB : chkB 0 B = true) (h : Rows tn B 0 (10 ^ 8))
    {p m : ℕ} (hm : 0 < m) (hc : 3540000 * m ^ 3 + 10 * p ^ 3 < tn * p ^ 3)
    (A : Set ℕ) (h3 : NtupleCondition A 3) (hA : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < (p : ℝ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at hc
    · exact h0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc' : 3540000 * (m : ℝ) ^ 3 + 10 * (p : ℝ) ^ 3 < tn * (p : ℝ) ^ 3 := by exact_mod_cast hc
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hp3 : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
  have hF : (0 : ℝ) < ((tn : ℝ) - 10) / 1180000 := by
    have : 0 < ((tn : ℝ) - 10) * (p : ℝ) ^ 3 := by nlinarith
    exact div_pos (pos_of_mul_pos_left this hp3.le) (by norm_num)
  refine liminf_lt_of_rows_real hB h hF (le_of_eq (by ring)) (div_pos hp' hm') ?_ A h3 hA
  rw [div_pow, div_mul_div_comm, lt_div_iff₀ (by positivity)]
  linarith

/-- targets for the open gates: `tn = 2486266` suffices for `9/8`, `tn = 2567761` for `111297/100000`. -/
theorem gate_nine_eighths : 3540000 * 8 ^ 3 + 10 * 9 ^ 3 < 2486266 * 9 ^ 3 := by norm_num
theorem gate_111297 : 3540000 * 100000 ^ 3 + 10 * 111297 ^ 3 < 2567761 * 111297 ^ 3 := by norm_num
theorem gate_1135 : 3540000 * 200 ^ 3 + 10 * 227 ^ 3 < 2421370 * 227 ^ 3 := by norm_num
theorem gate_113497 : 3540000 * 100000 ^ 3 + 10 * 113497 ^ 3 < 2421370 * 113497 ^ 3 := by norm_num

end Erdos41ChunkedRows

#print axioms Erdos41ChunkedRows.liminf_lt_of_rows
