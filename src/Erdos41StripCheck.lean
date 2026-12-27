import Erdos41StripCert
import Erdos41StripDefs

/-!
# Erdős Problem #41: all-`ℕ` checker for block-constant strip certificates, with soundness
Constants in `Erdos41StripDefs`.
PARTIAL result tooling; it does not settle `erdos_41`.
-/

open Finset

namespace Erdos41StripCheck

open Erdos41General Erdos41Reverse Erdos41Marginal Erdos41RankVar Erdos41RankCap Erdos41Strip
  Erdos41StripRow Erdos41StripCert

/-! ## soundness -/

theorem lsum_zip (f : Blk × ℕ → ℕ) : ∀ (B : List Blk) (xs : List ℕ), xs.length = B.length →
    (lsum f (B.zip xs) : ℝ) = ∑ p ∈ range B.length, (f (B.getD p default, xs.getD p 0) : ℝ)
  | [], xs, _ => by simp [lsum]
  | b :: t, [], h => by simp at h
  | b :: t, x :: xs, h => by
    have ih := lsum_zip f t xs (by simpa using h)
    simp only [List.zip_cons_cons, lsum, List.length_cons, sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero]
    push_cast; rw [ih]; ring

/-- assemble `chkS` from separately evaluated sums. -/
theorem chkS_of {tn y lo hi S1 S2 S3 S4 : ℕ} {B : List Blk} {xs : List ℕ} (h0 : xs.length = B.length)
    (h1 : s1 y lo hi (B.zip xs) = S1) (h2 : s2 y lo hi (B.zip xs) = S2) (h3 : s3 (B.zip xs) = S3)
    (h4 : s4 y lo hi (B.zip xs) = S4) (a : chkF tn lo S1 S2 S3 S4 = true)
    (b : chkF tn hi S1 S2 S3 S4 = true) : chkS tn y lo hi B xs = true := by
  unfold chkS; rw [h1, h2, h3, h4, a, b]; simp [h0]

/-- cumulative width. -/
def cu : List Blk → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | b :: t, p + 1 => b.w + cu t p

def E (B : List Blk) (p : ℕ) : ℕ := cu B p * T

theorem cu_succ : ∀ (B : List Blk) (p : ℕ), cu B (p + 1) = cu B p + (B.getD p default).w
  | [], 0 => rfl
  | [], p + 1 => rfl
  | b :: t, 0 => by cases t <;> simp [cu]
  | b :: t, p + 1 => by
    have := cu_succ t p
    simp only [cu, List.getD_cons_succ] at *; omega

theorem E_zero (B : List Blk) : E B 0 = 0 := by cases B <;> simp [E, cu]
theorem E_mono (B : List Blk) : Monotone (E B) :=
  monotone_nat_of_le_succ fun p => Nat.mul_le_mul_right _ (by rw [cu_succ]; omega)

theorem chk_end : ∀ (B : List Blk) (s : ℕ), chkB s B = true → s + cu B B.length = 10 ^ 7
  | [], s, h => by simpa [chkB, cu] using h
  | b :: t, s, h => by
    simp only [chkB, Bool.and_eq_true] at h
    have := chk_end t _ h.2
    simp only [List.length_cons, cu]; omega

theorem chk_get : ∀ (B : List Blk) (s p : ℕ), chkB s B = true → p < B.length →
    ((s + cu B (p + 1)) * 10 ^ 5 + 10 ^ 7) ^ 3 * 10 ^ 8 ≤ (B.getD p default).X * (10 ^ 12) ^ 3 ∧
    Q4N ((s + cu B p) * T) * 10 ^ 6 + 4 * (B.getD p default).ml * T * PD ≤
      Q4N ((s + cu B (p + 1)) * T) * 10 ^ 6 ∧
    Q4N ((s + cu B (p + 1)) * T) * 10 ^ 6 ≤
      Q4N ((s + cu B p) * T) * 10 ^ 6 + 4 * (B.getD p default).mh * T * PD ∧
    (B.getD p default).g ≤ 10 ^ 40
  | [], s, p, _, hp => by simp at hp
  | b :: t, s, 0, h, _ => by
    simp only [chkB, Bool.and_eq_true, decide_eq_true_eq] at h
    have e : cu (b :: t) 1 = b.w := by cases t <;> simp [cu]
    rw [e]; simp only [cu, List.getD_cons_zero, Nat.add_zero]
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  | b :: t, s, p + 1, h, hp => by
    simp only [chkB, Bool.and_eq_true] at h
    have := chk_get t (s + b.w) p h.2 (by simpa using hp)
    simpa only [cu, List.getD_cons_succ, Nat.add_assoc] using this

theorem T_cast : (T : ℝ) = 10 ^ 13 := by norm_num [T]

theorem E_end {B : List Blk} (h : chkB 0 B = true) : E B B.length = 10 ^ 20 := by
  have := chk_end B 0 h
  unfold E; rw [show cu B B.length = 10 ^ 7 by omega]; norm_num [T]

theorem ms_eq {m n : ℕ} (h : m ≤ n) :
    ∑ r ∈ Ico m n, al (10 ^ 20) r = ((Q4N n : ℝ) - Q4N m) / (4 * (PD : ℝ)) := by
  have hP : ((PD : ℕ) : ℝ) = P3 (10 ^ 20 + 1) := by unfold PD P3; push_cast; ring
  rw [hP]; unfold al
  rw [← sum_div, Erdos41RevTable.sum_P3 h]
  simp only [Erdos41RevTable.Q4, Q4N]; push_cast; field_simp

theorem ms_bd {B : List Blk} (h : chkB 0 B = true) {p : ℕ} (hp : p < B.length) :
    ((B.getD p default).ml : ℝ) * (10 ^ 13 / 10 ^ 6) ≤ ms (E B) (10 ^ 20) p ∧
    ms (E B) (10 ^ 20) p ≤ ((B.getD p default).mh : ℝ) * (10 ^ 13 / 10 ^ 6) := by
  obtain ⟨-, h1, h2, -⟩ := chk_get B 0 p h hp
  rw [Nat.zero_add, Nat.zero_add] at h1 h2
  unfold ms; rw [ms_eq (E_mono B (Nat.le_succ p))]
  have hP : (0 : ℝ) < (PD : ℕ) := by unfold PD; positivity
  have h1' : (Q4N (cu B p * T) : ℝ) * 10 ^ 6 + 4 * (B.getD p default).ml * T * (PD : ℕ) ≤
      Q4N (cu B (p + 1) * T) * 10 ^ 6 := by exact_mod_cast h1
  have h2' : (Q4N (cu B (p + 1) * T) : ℝ) * 10 ^ 6 ≤
      Q4N (cu B p * T) * 10 ^ 6 + 4 * (B.getD p default).mh * T * (PD : ℕ) := by exact_mod_cast h2
  rw [T_cast] at h1' h2'
  unfold E
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem wd_eq (B : List Blk) (p : ℕ) : wd (E B) p = (B.getD p default).w * 10 ^ 13 := by
  unfold wd E; rw [cu_succ, ← Nat.sub_mul, Nat.add_sub_cancel_left, Nat.cast_mul, T_cast]

theorem vv_symm (y lo hi : ℕ) (b c : Blk × ℕ) : vv y lo hi b c = vv y lo hi c b := by
  unfold vv; rw [Nat.add_comm b.2, min_comm b.1.X, Nat.add_comm b.1.X]
theorem vv_le (y lo hi : ℕ) (b c : Blk × ℕ) : vv y lo hi b c ≤ 10 ^ 9 :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem av_le (y : ℕ) (b c : Blk × ℕ) : av y b c ≤ 500000000 := by
  unfold av
  exact (Nat.div_le_div_left (le_max_right _ 200000) (by norm_num)).trans (by norm_num)

theorem vv_cap (y lo hi : ℕ) (b c : Blk × ℕ) :
    vv y lo hi b c * (640869 * min (min b.1.X c.1.X) (min (b.1.X + c.1.X - lo) hi)) ≤ 10 ^ 20 :=
  (Nat.mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
    (Nat.mul_le_mul_left _ (le_max_left _ 1))).trans (Nat.div_mul_le_self _ _)

end Erdos41StripCheck
