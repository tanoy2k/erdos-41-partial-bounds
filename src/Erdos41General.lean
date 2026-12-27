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
import Erdos41D4

/-!
# Erdős #41, iteration 9: general finite `d ≥ 2`, the paired radial-angular surplus, and `d = 8`

* `erdos_41_liminf_le_cbrt_B` : for every `d ≥ 2`, liminf |A ∩ [1,N]| / N^(1/3) ≤ (3 / B d)^(1/3).
* `paired_surplus` : simultaneous radial + angular remainder of the reciprocal tangents (G2).
* `accumulated_deficit` : the packing inequality with the complete surplus retained.
* `deficit_le_of_ceiling` : the accumulated surplus under an eventual ceiling `a_j < C j³`.
* `erdos_41_liminf_lt_1356` : the case `d = 8`.
This is a PARTIAL result; it does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41General

open Erdos41ZeroBridge Erdos41Dilation Erdos41Marginal

/-! ## constants for general `d` -/

/-- `P3 k = k (k+1) (k+2)`. -/
noncomputable def P3 (k : ℕ) : ℝ := (k : ℝ) * (k + 1) * (k + 2)

/-- order-statistic means `α_r = P3 (r+1) / P3 (d+1)` (`r` is the 0-based rank). -/
noncomputable def al (d r : ℕ) : ℝ := P3 (r + 1) / P3 (d + 1)

/-- off-diagonal double sum over ranks. -/
noncomputable def dsum (d : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, if r = s then 0 else f r s

noncomputable def DD (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) - 1)

/-- `B d = (d(d-1))⁻¹ ∑_{r ≠ s} 1/(1 + α_r - α_s)`. -/
noncomputable def B (d : ℕ) : ℝ := dsum d (fun r s => (1 + al d r - al d s)⁻¹) / DD d

/-- mean radial coefficient `κ_d = (d(d-1))⁻¹ ∑_{r ≠ s} 1/(1 + |α_s - α_r|)²`. -/
noncomputable def kap (d : ℕ) : ℝ := dsum d (fun r s => ((1 + |al d s - al d r|) ^ 2)⁻¹) / DD d

/-- tangent slopes. -/
noncomputable def lam (d : ℕ) (t : ℝ) (r s : ℕ) : ℝ :=
  if r < d ∧ s < d ∧ r ≠ s then t * (1 + al d r - al d s)⁻¹ else 0

noncomputable def g (d : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ Finset.range d, (lam d t r s ^ 2 - lam d t s r ^ 2)

noncomputable def Lam2 (d : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, lam d t r s ^ 2

noncomputable def G (d : ℕ) (t : ℝ) : ℝ := ∑ r ∈ Finset.range d, |g d t r|

theorem P3_pos (k : ℕ) : 0 < P3 (k + 1) := by unfold P3; positivity

theorem P3_mono {a b : ℕ} (h : a ≤ b) : P3 a ≤ P3 b := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  unfold P3; gcongr

theorem P3_lt {a b : ℕ} (h : a < b) : P3 a < P3 b := by
  have : (a : ℝ) < b := by exact_mod_cast h
  unfold P3
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  gcongr

theorem al_pos (d r : ℕ) : 0 < al d r := div_pos (P3_pos r) (P3_pos d)

theorem al_lt_one {d r : ℕ} (h : r < d) : al d r < 1 := by
  unfold al; rw [div_lt_one (P3_pos d)]; exact P3_lt (by omega)

theorem den_pos {d s : ℕ} (r : ℕ) (h : s < d) : 0 < 1 + al d r - al d s := by
  linarith [al_pos d r, al_lt_one h]

theorem al_abs {d r s : ℕ} (hr : r < d) (hs : s < d) : |al d s - al d r| < 1 := by
  rw [abs_lt]; constructor <;> linarith [al_pos d r, al_pos d s, al_lt_one hr, al_lt_one hs]

theorem DD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < DD d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold DD; nlinarith

theorem dsum_congr {d : ℕ} {f h : ℕ → ℕ → ℝ}
    (H : ∀ r < d, ∀ s < d, r ≠ s → f r s = h r s) : dsum d f = dsum d h := by
  unfold dsum
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  split_ifs with h'
  · rfl
  · exact H r (Finset.mem_range.mp hr) s (Finset.mem_range.mp hs) h'

theorem dsum_le {d : ℕ} {f h : ℕ → ℕ → ℝ}
    (H : ∀ r < d, ∀ s < d, r ≠ s → f r s ≤ h r s) : dsum d f ≤ dsum d h := by
  unfold dsum
  refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
  split_ifs with h'
  · exact le_rfl
  · exact H r (Finset.mem_range.mp hr) s (Finset.mem_range.mp hs) h'

theorem dsum_mul (d : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) : dsum d (fun r s => c * f r s) = c * dsum d f := by
  unfold dsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

theorem dsum_const (d : ℕ) (c : ℝ) : dsum d (fun _ _ => c) = DD d * c := by
  have h : ∀ r ∈ Finset.range d, ∑ s ∈ Finset.range d, (if r = s then (0 : ℝ) else c) =
      ((d : ℝ) - 1) * c := by
    intro r hr
    have e : ∀ s ∈ Finset.range d, (if r = s then (0 : ℝ) else c) = c - if r = s then c else 0 := by
      intro s _; split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hr]
    simp; ring
  unfold dsum DD
  rw [Finset.sum_congr rfl h]; simp; ring

theorem B_pos {d : ℕ} (hd : 2 ≤ d) : 0 < B d := by
  have h : DD d * (1 / 2) ≤ dsum d (fun r s => (1 + al d r - al d s)⁻¹) := by
    rw [← dsum_const]
    refine dsum_le fun r hr s hs _ => ?_
    rw [one_div]
    exact inv_anti₀ (den_pos r hs) (by linarith [al_pos d s, al_lt_one hr])
  exact div_pos (lt_of_lt_of_le (by linarith [DD_pos hd]) h) (DD_pos hd)

/-- the retained radial coefficient is uniformly positive. -/
theorem kap_ge {d : ℕ} (hd : 2 ≤ d) : 1 / 4 ≤ kap d := by
  unfold kap
  rw [le_div_iff₀ (DD_pos hd), mul_comm, ← dsum_const]
  refine dsum_le fun r hr s hs _ => ?_
  have h1 := al_abs hr hs
  have h0 := abs_nonneg (al d s - al d r)
  rw [one_div]
  exact inv_anti₀ (by positivity) (by nlinarith)

theorem lam_diag (d : ℕ) (t : ℝ) (r : ℕ) : lam d t r r = 0 := by simp [lam]

theorem lam_eq {d : ℕ} (t : ℝ) {r s : ℕ} (hr : r < d) (hs : s < d) :
    lam d t r s = if r = s then 0 else t * (1 + al d r - al d s)⁻¹ := by
  unfold lam
  by_cases h : r = s
  · simp [h]
  · simp [h, hr, hs]

theorem lam_sum {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, lam d t r s = t * (DD d * B d) := by
  have h : DD d * B d = dsum d (fun r s => (1 + al d r - al d s)⁻¹) := by
    unfold B; field_simp [(DD_pos hd).ne']
  rw [h, ← dsum_mul]
  unfold dsum
  exact Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs =>
    lam_eq t (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)

/-- closed form of the marginal coefficient, for every `d`. -/
theorem cg_closed (f : ℕ → ℝ) (d : ℕ) :
    cg f d * P3 (d + 1) = ∑ r ∈ Finset.range d, f r * P3 (r + 1) := by
  induction d with
  | zero => simp [cg]
  | succ e ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [cg, P3]; push_cast; field_simp; ring

/-- the exact coefficient identity `Λ₂ + c_g(d) = t² d(d-1) B_d`, for every `d ≥ 2`. -/
theorem key_id {d : ℕ} (hd : 2 ≤ d) (t : ℝ) : Lam2 d t + cg (g d t) d = t ^ 2 * (DD d * B d) := by
  have hc : cg (g d t) d = ∑ r ∈ Finset.range d, g d t r * al d r := by
    have := cg_closed (g d t) d
    rw [← eq_div_iff (P3_pos d).ne'] at this
    rw [this, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by unfold al; ring
  have hc2 : ∑ r ∈ Finset.range d, g d t r * al d r =
      ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, lam d t r s ^ 2 * (al d r - al d s) := by
    simp only [g, Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have h : DD d * B d = dsum d (fun r s => (1 + al d r - al d s)⁻¹) := by
    unfold B; field_simp [(DD_pos hd).ne']
  rw [hc, hc2, h, ← dsum_mul]
  unfold Lam2 dsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [lam_eq t (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)]
  split_ifs with h'
  · simp
  · have := (den_pos (d := d) r (Finset.mem_range.mp hs)).ne'
    field_simp; ring

theorem g_bound (d : ℕ) (t : ℝ) (r : ℕ) : |g d t r| ≤ G d t := by
  by_cases h : r < d
  · exact Finset.single_le_sum (f := fun r => |g d t r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr h)
  · have h0 : g d t r = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [lam, h]
    rw [h0, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-! ## rank transport for arbitrary subset size -/

theorem sum_offDiag_rk {d : ℕ} (S : Finset ℕ) (hS : S.card = d) (φ : ℕ → ℕ → ℝ)
    (hφ : ∀ r, φ r r = 0) :
    ∑ x ∈ S.offDiag, φ (rk S x.1) (rk S x.2) =
      ∑ r ∈ Finset.range d, ∑ s ∈ Finset.range d, φ r s := by
  rw [offDiag_sum_eq S (fun x => φ (rk S x.1) (rk S x.2)) (fun i => hφ _)]
  simp only
  rw [Finset.sum_congr rfl fun p _ => Erdos41D4.sum_rk S (fun s => φ (rk S p) s), hS]
  rw [Erdos41D4.sum_rk S (fun r => ∑ s ∈ Finset.range d, φ r s), hS]

theorem sum_offDiag_dsum {d : ℕ} (S : Finset ℕ) (hS : S.card = d) (φ : ℕ → ℕ → ℝ) :
    ∑ x ∈ S.offDiag, φ (rk S x.1) (rk S x.2) = dsum d φ := by
  unfold dsum
  rw [← sum_offDiag_rk S hS (fun r s => if r = s then 0 else φ r s) (fun r => by simp)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_offDiag] at hx
  rw [if_neg fun h => hx.2.2 (Erdos41D4.rk_injOn S hx.1 hx.2.1 h)]

theorem sum_offDiag_lin {d : ℕ} (t : ℝ) (S : Finset ℕ) (hS : S.card = d) (a : ℕ → ℝ) :
    ∑ x ∈ S.offDiag, lam d t (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2) =
      ∑ p ∈ S, g d t (rk S p) * a p := by
  rw [offDiag_sum_eq S (fun x => lam d t (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2))
    (fun i => by simp)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun p q => lam d t (rk S p) (rk S q) ^ 2 * a q)]
  have h1 : ∀ p ∈ S, ∑ q ∈ S, lam d t (rk S p) (rk S q) ^ 2 * a p =
      a p * ∑ s ∈ Finset.range d, lam d t (rk S p) s ^ 2 := by
    intro p _
    rw [← Finset.sum_mul, Erdos41D4.sum_rk S (fun s => lam d t (rk S p) s ^ 2), hS]; ring
  have h2 : ∀ q ∈ S, ∑ p ∈ S, lam d t (rk S p) (rk S q) ^ 2 * a q =
      a q * ∑ s ∈ Finset.range d, lam d t s (rk S q) ^ 2 := by
    intro q _
    rw [← Finset.sum_mul, Erdos41D4.sum_rk S (fun s => lam d t s (rk S q) ^ 2), hS]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [g, Finset.sum_sub_distrib]; ring

theorem choose_ratio (e k : ℕ) :
    DD (e + 2) * ((k + 2).choose (e + 2) : ℝ) =
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.choose e : ℝ) := by
  have e1 : ((k : ℝ) + 1 + 1) * ((k + 1).choose (e + 1) : ℝ) =
      ((k + 2).choose (e + 2) : ℝ) * ((e : ℝ) + 1 + 1) := by
    exact_mod_cast Erdos41D4.smc (k + 1) (e + 1)
  have e2 : ((k : ℝ) + 1) * (k.choose e : ℝ) = ((k + 1).choose (e + 1) : ℝ) * ((e : ℝ) + 1) := by
    exact_mod_cast Erdos41D4.smc k e
  unfold DD; push_cast
  linear_combination -((e : ℝ) + 1) * e1 - ((k : ℝ) + 2) * e2

/-! ## G2: the simultaneous radial-angular remainder -/

/-- exact reciprocal tangent identity: `1/s = (2λ/x - λ² s/x²) + (1 - λ s/x)²/s`. -/
theorem tangent_exact {s x lm : ℝ} (hs : s ≠ 0) (hx : x ≠ 0) :
    s⁻¹ = (2 * lm / x - lm ^ 2 * s / x ^ 2) + (1 - lm * s / x) ^ 2 / s := by
  field_simp; ring

/-- the exact weighted identity behind the paired surplus (an equality; nothing is dropped). -/
theorem paired_identity {A Y δ τ : ℝ} (hY : |Y| < A) :
    (1 + δ - τ * (A + Y)) ^ 2 / (A + Y) + (1 - δ - τ * (A - Y)) ^ 2 / (A - Y) =
      2 * (1 - τ * A) ^ 2 / A + 2 * (Y - δ * A) ^ 2 / (A * (A ^ 2 - Y ^ 2)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hY
  have hA : A ≠ 0 := by linarith
  have hp : A + Y ≠ 0 := by linarith
  have hm : A - Y ≠ 0 := by linarith
  have hq : A ^ 2 - Y ^ 2 ≠ 0 := by
    rw [show A ^ 2 - Y ^ 2 = (A + Y) * (A - Y) by ring]; exact mul_ne_zero hp hm
  field_simp
  ring

/-- **G2 (`p41_i9_paired_surplus`).** Radial and angular surplus are retained simultaneously. -/
theorem paired_surplus {A Y δ τ : ℝ} (hY : |Y| < A) (hδ : |δ| < 1) :
    2 * (1 - τ * A) ^ 2 / A + 2 * (Y - δ * A) ^ 2 / (A * (A ^ 2 - Y ^ 2)) ≤
      (1 + |δ|) ^ 2 * ((1 - τ * (A + Y) / (1 + δ)) ^ 2 / (A + Y)
        + (1 - τ * (A - Y) / (1 - δ)) ^ 2 / (A - Y)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hY
  obtain ⟨d1, d2⟩ := abs_lt.mp hδ
  have hp : 0 < A + Y := by linarith
  have hm : 0 < A - Y := by linarith
  have q1 : (1 : ℝ) + δ ≠ 0 := by linarith
  have q2 : (1 : ℝ) - δ ≠ 0 := by linarith
  rw [← paired_identity (δ := δ) (τ := τ) hY]
  have e1 : (1 + δ - τ * (A + Y)) ^ 2 = (1 + δ) ^ 2 * (1 - τ * (A + Y) / (1 + δ)) ^ 2 := by
    field_simp
  have e2 : (1 - δ - τ * (A - Y)) ^ 2 = (1 - δ) ^ 2 * (1 - τ * (A - Y) / (1 - δ)) ^ 2 := by
    field_simp
  rw [e1, e2, mul_div_assoc, mul_div_assoc ((1 - δ) ^ 2), mul_add ((1 + |δ|) ^ 2)]
  have b1 : (1 + δ) ^ 2 ≤ (1 + |δ|) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_abs_self δ]) 2
  have b2 : (1 - δ) ^ 2 ≤ (1 + |δ|) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [neg_abs_le δ]) 2
  gcongr

/-! ## row functionals -/

/-- complete tangent remainder of row `j`, averaged over `d`-subsets and ordered pairs. -/
noncomputable def Rem (a : ℕ → ℝ) (d : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Ico 1 j).powersetCard d, ∑ x ∈ S.offDiag,
    (1 - lam d t (rk S x.1) (rk S x.2) * (a x.1 + a j - a x.2) / (j : ℝ) ^ 3) ^ 2
      / (a x.1 + a j - a x.2)) / (DD d * ((j - 1).choose d : ℝ))

/-- radial surplus `κ_d (1 - t a_j / j³)² / a_j`. -/
noncomputable def Rad (a : ℕ → ℝ) (d : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  kap d * ((1 - t / (j : ℝ) ^ 3 * a j) ^ 2 / a j)

/-- angular surplus of one ordered pair: `Y = a_k - a_i`, `δ = α_s - α_r`. -/
noncomputable def angTerm (d : ℕ) (A Y : ℝ) (r s : ℕ) : ℝ :=
  ((1 + |al d s - al d r|) ^ 2)⁻¹ * ((Y - (al d s - al d r) * A) ^ 2 / (A * (A ^ 2 - Y ^ 2)))

/-- averaged angular surplus of row `j` (independent of `t`). -/
noncomputable def Ang (a : ℕ → ℝ) (d : ℕ) (j : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Ico 1 j).powersetCard d, ∑ x ∈ S.offDiag,
    angTerm d (a j) (a x.2 - a x.1) (rk S x.1) (rk S x.2)) / (DD d * ((j - 1).choose d : ℝ))

theorem pos_facts {A u v : ℝ} (h1 : 0 < u + A - v) (h2 : 0 < v + A - u) :
    0 < A ∧ |v - u| < A := by
  refine ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- The paired surplus survives the average over pairs and subsets. -/
theorem rad_add_ang_le_rem (a : ℕ → ℝ) {d j : ℕ} (hd : 2 ≤ d) (hj : d + 1 ≤ j) (t : ℝ)
    (hs : ∀ p ∈ (Finset.Ico 1 j).offDiag, 0 < a p.1 + a j - a p.2) :
    Rad a d t j + Ang a d j ≤ Rem a d t j := by
  have hc : (0 : ℝ) < ((j - 1).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hD := DD_pos hd
  have hDc : 0 < DD d * ((j - 1).choose d : ℝ) := mul_pos hD hc
  set q := (1 - t / (j : ℝ) ^ 3 * a j) ^ 2 / a j with hq
  have hS : ∀ S ∈ (Finset.Ico 1 j).powersetCard d,
      DD d * kap d * q + ∑ x ∈ S.offDiag, angTerm d (a j) (a x.2 - a x.1) (rk S x.1) (rk S x.2) ≤
      ∑ x ∈ S.offDiag,
        (1 - lam d t (rk S x.1) (rk S x.2) * (a x.1 + a j - a x.2) / (j : ℝ) ^ 3) ^ 2
          / (a x.1 + a j - a x.2) := by
    intro S hSm
    rw [Finset.mem_powersetCard] at hSm
    have hrad : DD d * kap d * q =
        ∑ x ∈ S.offDiag, ((1 + |al d (rk S x.2) - al d (rk S x.1)|) ^ 2)⁻¹ * q := by
      rw [← Finset.sum_mul, sum_offDiag_dsum S hSm.2 (fun r s => ((1 + |al d s - al d r|) ^ 2)⁻¹)]
      unfold kap; field_simp
    rw [hrad, ← Finset.sum_add_distrib]
    set F : ℕ × ℕ → ℝ := fun x =>
      (1 - lam d t (rk S x.1) (rk S x.2) * (a x.1 + a j - a x.2) / (j : ℝ) ^ 3) ^ 2
          / (a x.1 + a j - a x.2) with hF
    have hsw : ∑ x ∈ S.offDiag, F x = ∑ x ∈ S.offDiag, (F x.swap + F x) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, offDiag_swap_sum]; ring
    change _ ≤ ∑ x ∈ S.offDiag, F x
    rw [hsw]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mem_offDiag] at hx
    have hr : rk S x.1 < d := hSm.2 ▸ Erdos41D4.rk_lt hx.1
    have hs' : rk S x.2 < d := hSm.2 ▸ Erdos41D4.rk_lt hx.2.1
    have hne : rk S x.1 ≠ rk S x.2 := fun h => hx.2.2 (Erdos41D4.rk_injOn S hx.1 hx.2.1 h)
    have p1 := hs x (Finset.mem_offDiag.mpr ⟨hSm.1 hx.1, hSm.1 hx.2.1, hx.2.2⟩)
    have p2 := hs x.swap (Finset.mem_offDiag.mpr ⟨hSm.1 hx.2.1, hSm.1 hx.1, Ne.symm hx.2.2⟩)
    simp only [Prod.fst_swap, Prod.snd_swap] at p2
    obtain ⟨hA, hY⟩ := pos_facts p1 p2
    have hδ := al_abs hr hs'
    have key := paired_surplus (τ := t / (j : ℝ) ^ 3) hY hδ
    set δ := al d (rk S x.2) - al d (rk S x.1) with hδd
    have hK : 0 < (1 + |δ|) ^ 2 := by positivity
    have f1 : F x = (1 - t / (j : ℝ) ^ 3 * (a j - (a x.2 - a x.1)) / (1 - δ)) ^ 2
        / (a j - (a x.2 - a x.1)) := by
      simp only [hF]
      rw [lam_eq t hr hs', if_neg hne, show 1 + al d (rk S x.1) - al d (rk S x.2) = 1 - δ by
        rw [hδd]; ring, show a x.1 + a j - a x.2 = a j - (a x.2 - a x.1) by ring]
      congr 2; ring
    have f2 : F x.swap = (1 - t / (j : ℝ) ^ 3 * (a j + (a x.2 - a x.1)) / (1 + δ)) ^ 2
        / (a j + (a x.2 - a x.1)) := by
      simp only [hF, Prod.fst_swap, Prod.snd_swap]
      rw [lam_eq t hs' hr, if_neg (Ne.symm hne),
        show 1 + al d (rk S x.2) - al d (rk S x.1) = 1 + δ by rw [hδd]; ring,
        show a x.2 + a j - a x.1 = a j + (a x.2 - a x.1) by ring]
      congr 2; ring
    rw [f1, f2]
    have key2 := mul_le_mul_of_nonneg_left key (inv_pos.mpr hK).le
    rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at key2
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right key2 (by norm_num : (0 : ℝ) ≤ 2))
    simp only [angTerm, hq, ← hδd]; ring
  have hsum := Finset.sum_le_sum hS
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, Nat.card_Ico,
    nsmul_eq_mul] at hsum
  unfold Rem Ang Rad
  rw [← hq, le_div_iff₀ hDc, add_mul, div_mul_cancel₀ _ hDc.ne']
  refine le_trans (le_of_eq ?_) hsum
  ring

/-! ## the row lemma for general `d`, keeping the exact remainder -/

theorem row_lower (a : ℕ → ℝ) {d j : ℕ} (hd : 2 ≤ d) (hj : d + 1 ≤ j) (hj4 : 4 ≤ j) (t : ℝ)
    (hs : ∀ p ∈ (Finset.Ico 1 j).offDiag, 0 < a p.1 + a j - a p.2) :
    w j * (2 * (t * B d) * (j : ℝ) ^ 3 - Lam2 d t / DD d * a j - U a (g d t) j d / DD d)
        + w j * (j : ℝ) ^ 6 * Rem a d t j
      ≤ ∑ p ∈ (Finset.Ico 1 j).offDiag, (a p.1 + a j - a p.2)⁻¹ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  obtain ⟨hr0, hr1⟩ := row_factor (m + 3) hj4
  set J : ℝ := ((m + 3 : ℕ) : ℝ) with hJ
  set ρ := J ^ 6 * w (m + 3) / ((J - 1) * (J - 2)) with hρ
  set X := J ^ 3 with hX
  have hJpos : 0 < J := by rw [hJ]; positivity
  have hX0 : 0 < X := by positivity
  set T := Finset.Ico 1 (m + 3) with hTdef
  have hTc : T.card = m + 2 := by simp [hTdef]
  have hmix := Erdos41D4.pair_mixture T e (fun p => (a p.1 + a (m + 3) - a p.2)⁻¹)
  rw [hTc, show m + 2 - 2 = m by omega] at hmix
  have hc2 : (0 : ℝ) < (m.choose e : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc4 : (0 : ℝ) < ((m + 2).choose (e + 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hD := DD_pos hd
  set F : Finset ℕ → ℕ × ℕ → ℝ := fun S x =>
    (1 - lam (e + 2) t (rk S x.1) (rk S x.2) * (a x.1 + a (m + 3) - a x.2) / X) ^ 2
      / (a x.1 + a (m + 3) - a x.2) with hF
  have hS : ∀ S ∈ T.powersetCard (e + 2),
      ρ / X ^ 2 * (2 * X * (t * (DD (e + 2) * B (e + 2))) - Lam2 (e + 2) t * a (m + 3)
        - ∑ p ∈ S, g (e + 2) t (rk S p) * a p) + ρ * ∑ x ∈ S.offDiag, F S x ≤
        ∑ x ∈ S.offDiag, (a x.1 + a (m + 3) - a x.2)⁻¹ := by
    intro S hSm
    rw [Finset.mem_powersetCard] at hSm
    have hterm : ∀ x ∈ S.offDiag,
        ρ / X ^ 2 * (2 * X * lam (e + 2) t (rk S x.1) (rk S x.2)
          - lam (e + 2) t (rk S x.1) (rk S x.2) ^ 2 * a (m + 3)
          - lam (e + 2) t (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2)) + ρ * F S x
          ≤ (a x.1 + a (m + 3) - a x.2)⁻¹ := by
      intro x hx
      have hxT : x ∈ T.offDiag := by
        rw [Finset.mem_offDiag] at hx ⊢; exact ⟨hSm.1 hx.1, hSm.1 hx.2.1, hx.2.2⟩
      have hp := hs x hxT
      have ht := tangent_exact (lm := lam (e + 2) t (rk S x.1) (rk S x.2)) hp.ne' hX0.ne'
      have hle : ρ * (a x.1 + a (m + 3) - a x.2)⁻¹ ≤ (a x.1 + a (m + 3) - a x.2)⁻¹ :=
        mul_le_of_le_one_left (inv_pos.mpr hp).le hr1
      refine le_trans (le_of_eq ?_) hle
      conv_rhs => rw [ht]
      rw [mul_add]
      congr 1
      field_simp; ring
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_offDiag_lin t S hSm.2 a,
      sum_offDiag_rk S hSm.2 (fun r s => lam (e + 2) t r s) (lam_diag _ t),
      sum_offDiag_rk S hSm.2 (fun r s => lam (e + 2) t r s ^ 2) (fun r => by simp [lam_diag]),
      lam_sum hd]
    simp only [Lam2]
  have hsum := Finset.sum_le_sum hS
  rw [hmix, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_powersetCard, hTc, nsmul_eq_mul] at hsum
  have hN : ∑ S ∈ T.powersetCard (e + 2), ∑ p ∈ S, g (e + 2) t (rk S p) * a p =
      N a (g (e + 2) t) (m + 3) (e + 2) := rfl
  rw [hN] at hsum
  have hU : U a (g (e + 2) t) (m + 3) (e + 2) =
      N a (g (e + 2) t) (m + 3) (e + 2) / ((m + 2).choose (e + 2) : ℝ) := by simp [U]
  have hR : Rem a (e + 2) t (m + 3) =
      (∑ S ∈ T.powersetCard (e + 2), ∑ x ∈ S.offDiag, F S x) /
        (DD (e + 2) * ((m + 2).choose (e + 2) : ℝ)) := rfl
  rw [hU, hR]
  set RS := ∑ S ∈ T.powersetCard (e + 2), ∑ x ∈ S.offDiag, F S x
  set NN := N a (g (e + 2) t) (m + 3) (e + 2)
  have hrat := choose_ratio e m
  have hJ1 : J - 1 = (m : ℝ) + 2 := by rw [hJ]; push_cast; ring
  have hJ2 : J - 2 = (m : ℝ) + 1 := by rw [hJ]; push_cast; ring
  rw [hJ1, hJ2] at hρ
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

/-! ## the accumulated inequality with explicit deficit -/

/-- **Interface for the surplus ledger.** All rows `L ≤ j ≤ M`, any tangent scale `t`, any `d ≥ 2`:
main term + accumulated radial surplus + accumulated angular surplus ≤ harmonic budget + endpoints. -/
theorem accumulated_deficit {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) (t : ℝ) {L M : ℕ} (hdL : d + 1 ≤ L) (hL4 : 4 ≤ L) (hLM : L ≤ M) :
    ∑ j ∈ Finset.Icc L M, w j * (2 * (t * B d) * (j : ℝ) ^ 3 - t ^ 2 * B d * (rank A j : ℝ))
      + ∑ j ∈ Finset.Icc L M, w j * (j : ℝ) ^ 6 *
          (Rad (fun i => (rank A i : ℝ)) d t j + Ang (fun i => (rank A i : ℝ)) d j)
      ≤ hsum (2 * rank A M)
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
        + w j * (j : ℝ) ^ 6 * (Rad a d t j + Ang a d j)
        ≤ ∑ b ∈ (Finset.Ico 1 j).offDiag, ((sv A ⟨j, b⟩ : ℤ) : ℝ)⁻¹ := by
    intro j hj
    have hjL := (Finset.mem_Icc.mp hj).1
    have h1 := row_lower a hd (hdL.trans hjL) (hL4.trans hjL) t (hpos j hj)
    have h2 := rad_add_ang_le_rem a hd (hdL.trans hjL) t (hpos j hj)
    have hw : 0 ≤ w j * (j : ℝ) ^ 6 := mul_nonneg (w_pos j (by omega)).le (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hw
    refine (by linarith : _ ≤ _).trans (h1.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)))
    simp only [sv, a]; push_cast; ring_nf
  have hlow : ∑ j ∈ Finset.Icc L M,
      (w j * (2 * (t * B d) * (j : ℝ) ^ 3 - Lam2 d t / DD d * a j - U a (g d t) j d / DD d)
        + w j * (j : ℝ) ^ 6 * (Rad a d t j + Ang a d j))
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
  have hup := hlow.trans (packing h3 hA M)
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
  rw [Finset.sum_add_distrib, hsplit] at hup
  have hm2 := div_le_div_of_nonneg_right hmarg hD.le
  linarith

/-! ## ceiling form -/

theorem Rad_nonneg {a : ℕ → ℝ} {d j : ℕ} (hd : 2 ≤ d) (t : ℝ) (ha : 0 ≤ a j) : 0 ≤ Rad a d t j := by
  have := kap_ge hd
  unfold Rad; positivity

theorem Ang_nonneg {a : ℕ → ℝ} {d j : ℕ} (hd : 2 ≤ d)
    (hs : ∀ p ∈ (Finset.Ico 1 j).offDiag, 0 < a p.1 + a j - a p.2) : 0 ≤ Ang a d j := by
  refine div_nonneg (Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun x hx => ?_)
    (mul_nonneg (DD_pos hd).le (Nat.cast_nonneg _))
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.mem_offDiag] at hx
  have p1 := hs x (Finset.mem_offDiag.mpr ⟨hS.1 hx.1, hS.1 hx.2.1, hx.2.2⟩)
  have p2 := hs x.swap (Finset.mem_offDiag.mpr ⟨hS.1 hx.2.1, hS.1 hx.1, Ne.symm hx.2.2⟩)
  simp only [Prod.fst_swap, Prod.snd_swap] at p2
  obtain ⟨hA, hY⟩ := pos_facts p1 p2
  obtain ⟨y1, y2⟩ := abs_lt.mp hY
  have : 0 < a j ^ 2 - (a x.2 - a x.1) ^ 2 := by nlinarith
  unfold angTerm; positivity

/-- accumulated radial + angular surplus on rows `L..M`. -/
noncomputable def Deficit (A : Set ℕ) (d : ℕ) (t : ℝ) (L M : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc L M, w j * (j : ℝ) ^ 6 *
    (Rad (fun i => (rank A i : ℝ)) d t j + Ang (fun i => (rank A i : ℝ)) d j)

theorem Deficit_nonneg {A : Set ℕ} (hA : A.Infinite) {d : ℕ} (hd : 2 ≤ d) (t : ℝ) {L M : ℕ}
    (hL : 1 ≤ L) : 0 ≤ Deficit A d t L M := by
  refine Finset.sum_nonneg fun j hj => ?_
  have hj1 : 1 ≤ j := hL.trans (Finset.mem_Icc.mp hj).1
  refine mul_nonneg (mul_nonneg (w_pos j hj1).le (by positivity)) (add_nonneg
    (Rad_nonneg hd t (Nat.cast_nonneg _)) (Ang_nonneg hd fun p hp => ?_))
  rw [Finset.mem_offDiag, Finset.mem_Ico, Finset.mem_Ico] at hp
  have h1 : (rank A p.2 : ℝ) < rank A j := by
    exact_mod_cast rank_lt hA hp.2.1.1 hp.2.1.2
  have h2 : (0 : ℝ) ≤ rank A p.1 := Nat.cast_nonneg _
  linarith

/-- **Surplus budget under a ceiling.** If eventually `a_j < C j³`, then for each `d ≥ 2`, `t`,
the accumulated surplus is at most `(3 - 2tB + t²BC) H_M + K`, uniformly in `M`. -/
theorem deficit_le_of_ceiling {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) {t : ℝ} {C : ℝ} (hC : 0 < C) (hβ : 0 ≤ 2 * (t * B d) - t ^ 2 * B d * C)
    {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    ∃ K : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ M ≥ L₀,
      Deficit A d t L₀ M ≤ (3 - 2 * (t * B d) + t ^ 2 * B d * C) * hsum M + K := by
  set L := j₀ + d + 4 with hLdef
  have hL1 : 1 ≤ L := by omega
  set β := 2 * (t * B d) - t ^ 2 * B d * C with hβd
  set K₁ := ((L : ℝ) + 3) * w L * rank A L with hK1
  have hD := DD_pos hd
  have hG : 0 ≤ G d t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + Real.log (2 * C) + β * (L + 12) + d * ((C + K₁) * G d t) / DD d, L, hL1,
    fun M hM => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hacc := accumulated_deficit h3 hA hd t (L := L) (M := M) (by omega) (by omega) hM
  have hrM := (rank_mem hA M).2
  have hceilM := hceil M (by omega)
  have hup : hsum (2 * rank A M) ≤ 3 * hsum M + (1 + Real.log (2 * C)) :=
    hsum_cubic (by omega) hM1 (by positivity) (by push_cast; nlinarith)
  have hmain : β * (hsum M - L - 12) ≤ ∑ j ∈ Finset.Icc L M,
      w j * (2 * (t * B d) * (j : ℝ) ^ 3 - t ^ 2 * B d * (rank A j : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (sum_cube_w_ge M L hL1) hβ).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := hL1.trans (Finset.mem_Icc.mp hj).1
    have hc := hceil j (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hB : 0 ≤ t ^ 2 * B d := mul_nonneg (sq_nonneg _) (B_pos hd).le
    have key := mul_le_mul_of_nonneg_left hc.le (mul_nonneg (w_pos j hj1).le hB)
    simp only [hβd]
    nlinarith [key]
  have hend : (M : ℝ) * w M * rank A M ≤ C := by
    have hMw : 0 ≤ (M : ℝ) * w M := mul_nonneg (Nat.cast_nonneg _) (w_pos M hM1).le
    have h1 := M_w_le M hM1
    have h2 : (M : ℝ) * w M * rank A M ≤ (M : ℝ) * w M * (C * (M : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hceilM.le hMw
    nlinarith
  have hE : d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G d t) / DD d ≤
      d * ((C + K₁) * G d t) / DD d := by
    rw [← hK1]; gcongr
  have hfold : Deficit A d t L M = ∑ j ∈ Finset.Icc L M, w j * (j : ℝ) ^ 6 *
      (Rad (fun i => (rank A i : ℝ)) d t j + Ang (fun i => (rank A i : ℝ)) d j) := rfl
  rw [← hfold] at hacc
  have e : (3 - 2 * (t * B d) + t ^ 2 * B d * C) = 3 - β := by rw [hβd]; ring
  rw [e]
  nlinarith [hacc, hup, hmain, hE]

/-- An eventual ceiling `a_j < C j³` forces `B_d ≤ 3 C`, for every `d ≥ 2`. -/
theorem ceiling_ge {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hC : 0 < C) {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    B d ≤ 3 * C := by
  by_contra hlt
  push Not at hlt
  have hB := B_pos hd
  have e : 2 * (C⁻¹ * B d) - C⁻¹ ^ 2 * B d * C = B d / C := by field_simp; ring
  obtain ⟨K, L₀, hL, hdef⟩ := deficit_le_of_ceiling h3 hA hd (t := C⁻¹) hC
    (by rw [e]; positivity) hceil
  have e2 : 3 - 2 * (C⁻¹ * B d) + C⁻¹ ^ 2 * B d * C = -(B d / C - 3) := by linarith
  rw [e2] at hdef
  have hγ : 0 < B d / C - 3 := by rw [sub_pos, lt_div_iff₀ hC]; exact hlt
  obtain ⟨M, hM1, hM2⟩ := ((hsum_tendsto.eventually_ge_atTop ((|K| + 1) / (B d / C - 3))).and
    (eventually_ge_atTop L₀)).exists
  have h1 := hdef M hM2
  have h0 := Deficit_nonneg hA hd C⁻¹ (L := L₀) (M := M) hL
  rw [div_le_iff₀ hγ] at hM1
  nlinarith [le_abs_self K]

/-- cube-root bookkeeping: any `b > 0` with `b ≤ 3C` for every eventual ceiling `C`. -/
theorem liminf_le_of_ceiling {A : Set ℕ} (hA : A.Infinite) {b : ℝ} (hb : 0 < b)
    (H : ∀ C : ℝ, 0 < C → ∀ j₀ : ℕ, (∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) → b ≤ 3 * C) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (3 / b : ℝ) ^ (1/3 : ℝ) := by
  refine liminf_le_of_trials (Real.rpow_nonneg (by positivity) _) fun c hc0 hc => ?_
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (eventual_cubic hA hc0 hc)
  have h1 := H (c ^ 3)⁻¹ (by positivity) j₀ hj₀
  have hc3 : c ^ 3 ≤ 3 / b := by
    have : 0 < c ^ 3 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ this] at h1
    rw [le_div_iff₀ hb]; linarith
  by_contra hgt
  push Not at hgt
  have h3 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
  have h4 : ((3 / b : ℝ) ^ (1/3 : ℝ)) ^ 3 = 3 / b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  linarith

/-- **End-to-end, every `d ≥ 2`.** `liminf |A ∩ [1,N]| / N^(1/3) ≤ (3 / B_d)^(1/3)`. -/
theorem erdos_41_liminf_le_cbrt_B (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) {d : ℕ} (hd : 2 ≤ d) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (3 / B d : ℝ) ^ (1/3 : ℝ) :=
  liminf_le_of_ceiling h_infinite (B_pos hd) fun _ hC _ hceil =>
    ceiling_ge h_triple h_infinite hd hC hceil

/-- cube comparison: `3 < b q³` gives `(3/b)^(1/3) < q`. -/
theorem cbrt_lt {b q : ℝ} (hb : 0 < b) (hq : 0 < q) (h : 3 < b * q ^ 3) :
    (3 / b : ℝ) ^ (1/3 : ℝ) < q := by
  by_contra hge
  push Not at hge
  have h3 := pow_le_pow_left₀ hq.le hge 3
  have h4 : ((3 / b : ℝ) ^ (1/3 : ℝ)) ^ 3 = 3 / b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h4, le_div_iff₀ hb] at h3
  linarith

/-! ## `d = 8` -/

/-- rational lower certificate for `B 8` (the exact value is computed in `i9_d8_paired_surplus.py`). -/
theorem B8_ge : 12057 / 10000 ≤ B 8 := by
  simp only [B, DD, dsum, al, P3, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- **d = 8:** `liminf < 1356/1000`. -/
theorem erdos_41_liminf_lt_1356 (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < 1356 / 1000 := by
  refine (erdos_41_liminf_le_cbrt_B A h_triple h_infinite (d := 8) (by norm_num)).trans_lt
    (cbrt_lt (B_pos (by norm_num)) (by norm_num) ?_)
  nlinarith [B8_ge]

end Erdos41General
