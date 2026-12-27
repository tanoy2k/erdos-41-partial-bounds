import Erdos41Strip
import Erdos41RevTable

/-!
# Erdős Problem #41: block-constant tables for the strip ledger
`val_ge`: exact lower bound of `Erdos41Strip.Val` for tables that are constant on rank blocks.
PARTIAL result tooling; it does not settle `erdos_41`.
-/

open Finset

namespace Erdos41StripCert

open Erdos41General Erdos41Reverse Erdos41Marginal Erdos41RankVar Erdos41RankCap Erdos41Strip
  Erdos41StripRow

theorem sum_blocks (E : ℕ → ℕ) (hE : Monotone E) (h0 : E 0 = 0) (F : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ range (E n), F r = ∑ p ∈ range n, ∑ r ∈ Ico (E p) (E (p + 1)), F r := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ, ← ih, range_eq_Ico, range_eq_Ico,
      sum_Ico_consecutive _ (Nat.zero_le _) (hE (Nat.le_succ n))]

/-- block index of a rank. -/
def bl (E : ℕ → ℕ) (n r : ℕ) : ℕ := Nat.findGreatest (fun p => E p ≤ r) n

theorem bl_spec {E : ℕ → ℕ} (h0 : E 0 = 0) {n r : ℕ} (hr : r < E n) :
    bl E n r < n ∧ E (bl E n r) ≤ r ∧ r < E (bl E n r + 1) := by
  have h1 : E (bl E n r) ≤ r :=
    Nat.findGreatest_spec (P := fun p => E p ≤ r) (Nat.zero_le n) (by simp [h0])
  have h2 : bl E n r ≤ n := Nat.findGreatest_le n
  have h3 : bl E n r < n := by
    rcases h2.lt_or_eq with h | h
    · exact h
    · rw [h] at h1; omega
  refine ⟨h3, h1, ?_⟩
  by_contra h; push Not at h
  exact Nat.findGreatest_is_greatest (P := fun p => E p ≤ r) (Nat.lt_succ_self _) h3 h

theorem bl_eq {E : ℕ → ℕ} (hE : Monotone E) {n p r : ℕ} (hp : p < n)
    (h1 : E p ≤ r) (h2 : r < E (p + 1)) : bl E n r = p := by
  apply le_antisymm
  · by_contra h; push Not at h
    have a1 : E (bl E n r) ≤ r :=
      Nat.findGreatest_of_ne_zero (P := fun p => E p ≤ r) (m := bl E n r) rfl (by omega)
    have := hE (show p + 1 ≤ bl E n r from h)
    omega
  · exact Nat.le_findGreatest hp.le h1

/-- block widths. -/
noncomputable def wd (E : ℕ → ℕ) (p : ℕ) : ℝ := ((E (p + 1) - E p : ℕ) : ℝ)
/-- block mass of the order-statistic means. -/
noncomputable def ms (E : ℕ → ℕ) (d p : ℕ) : ℝ := ∑ r ∈ Ico (E p) (E (p + 1)), al d r

theorem sum_bl {E : ℕ → ℕ} (hE : Monotone E) (h0 : E 0 = 0) (n : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ range (E n), F (bl E n r) = ∑ p ∈ range n, wd E p * F p := by
  rw [sum_blocks E hE h0]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_congr rfl fun r hr => by
    rw [bl_eq hE (mem_range.mp hp) (mem_Ico.mp hr).1 (mem_Ico.mp hr).2]]
  simp [wd]

theorem sum_bl_al {E : ℕ → ℕ} (hE : Monotone E) (h0 : E 0 = 0) (n d : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ range (E n), F (bl E n r) * al d r = ∑ p ∈ range n, F p * ms E d p := by
  rw [sum_blocks E hE h0]
  refine sum_congr rfl fun p hp => ?_
  rw [ms, mul_sum]
  exact sum_congr rfl fun r hr => by
    rw [bl_eq hE (mem_range.mp hp) (mem_Ico.mp hr).1 (mem_Ico.mp hr).2]

/-- block row weight. -/
noncomputable def Gb (E : ℕ → ℕ) (n : ℕ) (lm : ℝ) (a v : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ q ∈ range n, wd E q * (lm * v p q ^ 2 - a p q ^ 2 + a q p ^ 2)

theorem dsum_ge {d : ℕ} (f : ℕ → ℕ → ℝ) {K : ℝ} (h : ∀ r < d, f r r ≤ K) :
    (∑ r ∈ range d, ∑ s ∈ range d, f r s) - d * K ≤ dsum d f := by
  rw [Erdos41RevTable.dsum_full, ← range_eq_Ico]
  have : ∑ r ∈ range d, f r r ≤ ∑ _r ∈ range d, K := sum_le_sum fun r hr => h r (mem_range.mp hr)
  simp at this; linarith

theorem Th2_le (d : ℕ) (f : ℕ → ℕ → ℝ) : Th2 d f ≤ ∑ r ∈ range d, ∑ s ∈ range d, f r s ^ 2 := by
  unfold Th2
  refine sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
  unfold th; split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (f r s)

theorem Gw_ge {E : ℕ → ℕ} (hE : Monotone E) (h0 : E 0 = 0) (n : ℕ) {lm H : ℝ} (hlm : 0 ≤ lm)
    (a v : ℕ → ℕ → ℝ) (hv0 : ∀ p q, 0 ≤ v p q) (hvH : ∀ p q, v p q ≤ H)
    (hvs : ∀ p q, v p q = v q p) {r : ℕ} (hr : r < E n) :
    Gb E n lm a v (bl E n r) - lm * H ^ 2 ≤
      Gw (E n) lm (fun r s => a (bl E n r) (bl E n s)) (fun r s => v (bl E n r) (bl E n s)) r := by
  have e1 : Gb E n lm a v (bl E n r) - lm * H ^ 2 = ∑ s ∈ range (E n),
      ((lm * v (bl E n r) (bl E n s) ^ 2 - a (bl E n r) (bl E n s) ^ 2 + a (bl E n s) (bl E n r) ^ 2)
        - if s = r then lm * H ^ 2 else 0) := by
    rw [sum_sub_distrib, sum_bl hE h0 n (fun q => lm * v (bl E n r) q ^ 2 - a (bl E n r) q ^ 2
      + a q (bl E n r) ^ 2), sum_ite_eq' , if_pos (mem_range.mpr hr)]
    rfl
  rw [e1]
  unfold Gw g2 gF
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun s hs => ?_
  have hs' := mem_range.mp hs
  by_cases h : s = r
  · subst h
    have := pow_le_pow_left₀ (hv0 (bl E n s) (bl E n s)) (hvH (bl E n s) (bl E n s)) 2
    have := mul_le_mul_of_nonneg_left this hlm
    simp [th]; linarith
  · have h' : r ≠ s := fun e => h e.symm
    simp only [th, hr, hs', h, h', ne_eq, not_false_eq_true, and_self, if_true, if_false]
    rw [hvs (bl E n s) (bl E n r)]
    linarith

/-- **Block evaluation of the strip value.** -/
theorem val_ge {E : ℕ → ℕ} (hE : Monotone E) (h0 : E 0 = 0) (n : ℕ) (hd : 2 ≤ E n) {lm H Ka δ f : ℝ}
    (hlm : 0 ≤ lm) (hf : 0 ≤ f)
    (gb : ℕ → ℝ) (a v : ℕ → ℕ → ℝ) (haK : ∀ p q, a p q ≤ Ka)
    (hv0 : ∀ p q, 0 ≤ v p q) (hvH : ∀ p q, v p q ≤ H) (hvs : ∀ p q, v p q = v q p) :
    ((∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * (2 * a p q + lm * v p q))
      - ((∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * (a p q ^ 2 + lm / 2 * v p q ^ 2))
          - ∑ p ∈ range n, gb p * ms E (E n) p) * f
      - (∑ p ∈ range n, max (gb p - Gb E n lm a v p) 0 * ms E (E n) p)
      - (E n) * (2 * Ka + lm * H + lm * H ^ 2)) / DD (E n) - lm * Pn (E n) H δ ≤
    Val (E n) lm H δ (fun r => gb (bl E n r)) (fun r s => a (bl E n r) (bl E n s))
      (fun r s => v (bl E n r) (bl E n s)) f := by
  unfold Val
  refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ (DD_pos hd).le) _
  have hdd : ∀ F : ℕ → ℕ → ℝ, ∑ r ∈ range (E n), ∑ s ∈ range (E n), F (bl E n r) (bl E n s) =
      ∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * F p q := by
    intro F
    rw [← sum_bl hE h0 n (fun p => ∑ q ∈ range n, wd E q * F p q)]
    exact sum_congr rfl fun r _ => sum_bl hE h0 n (F (bl E n r))
  have d1 := dsum_ge (d := E n) (fun r s => a (bl E n r) (bl E n s)) (fun r _ => haK _ _)
  have d2 := dsum_ge (d := E n) (fun r s => v (bl E n r) (bl E n s)) (fun r _ => hvH _ _)
  have t1 := Th2_le (E n) (fun r s => a (bl E n r) (bl E n s))
  have t2 := Th2_le (E n) (fun r s => v (bl E n r) (bl E n s))
  rw [hdd a] at d1
  rw [hdd v] at d2
  rw [hdd (fun p q => a p q ^ 2)] at t1
  rw [hdd (fun p q => v p q ^ 2)] at t2
  have c1 : cg (fun r => gb (bl E n r)) (E n) = ∑ p ∈ range n, gb p * ms E (E n) p := by
    rw [cg_eq, sum_bl_al hE h0]
  have c2 : cg (mis (E n) lm (fun r => gb (bl E n r)) (fun r s => a (bl E n r) (bl E n s))
      (fun r s => v (bl E n r) (bl E n s))) (E n) ≤
      (∑ p ∈ range n, max (gb p - Gb E n lm a v p) 0 * ms E (E n) p) + E n * (lm * H ^ 2) := by
    rw [cg_eq, ← sum_bl_al hE h0 n (E n) (fun p => max (gb p - Gb E n lm a v p) 0)]
    have : (E n : ℝ) * (lm * H ^ 2) = ∑ _r ∈ range (E n), lm * H ^ 2 := by simp
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    have hr' := mem_range.mp hr
    have g1 := Gw_ge hE h0 n hlm a v hv0 hvH hvs hr'
    have h1 := al_pos (E n) r
    have h2 := al_lt_one hr'
    have hp : 0 ≤ lm * H ^ 2 := by positivity
    have g2 : mis (E n) lm (fun r => gb (bl E n r)) (fun r s => a (bl E n r) (bl E n s))
        (fun r s => v (bl E n r) (bl E n s)) r ≤
        max (gb (bl E n r) - Gb E n lm a v (bl E n r)) 0 + lm * H ^ 2 := by
      unfold mis
      refine max_le ?_ (by positivity)
      have := le_max_left (gb (bl E n r) - Gb E n lm a v (bl E n r)) 0
      linarith
    have g3 := mul_le_mul_of_nonneg_right g2 h1.le
    nlinarith
  rw [c1]
  have s1 : ∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * (2 * a p q + lm * v p q) =
      2 * (∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * a p q) +
      lm * (∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * v p q) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have s2 : ∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * (a p q ^ 2 + lm / 2 * v p q ^ 2) =
      (∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * a p q ^ 2) +
      lm / 2 * (∑ p ∈ range n, wd E p * ∑ q ∈ range n, wd E q * v p q ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [s1, s2]
  have d2' := mul_le_mul_of_nonneg_left d2 hlm
  have t2' := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ lm / 2)
  have t3 := mul_le_mul_of_nonneg_right (add_le_add t1 t2') hf
  linarith

end Erdos41StripCert
