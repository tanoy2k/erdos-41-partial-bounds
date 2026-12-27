import Erdos41StripRow

/-!
# Erdős Problem #41: the strip ledger, end to end (generic, certificate-driven)

Each row `k` picks its own forward table `A` and reverse table `φ` as a function of its normalized
top `f_k = c a_k / k³ ∈ (0,1]` (`c = 1/C`). The forward and reverse linear rank terms of the row
are compared with ONE fixed price vector `g`. The part of `g` not covered by the row weight
`Gw = (λ/2) g2 φ − gF A` is charged by the exact order-statistic cube bound (`U_cube_le`).
`g` itself is aggregated by a single common marginal. No common top deficit is used.

* `Val` : normalized row value
  `(2 ΣA + λ Σφ − (Σ A² + (λ/2) Σ φ² − cg g) f − cg (g − Gw)₊) / (d(d−1)) − λ Pn`.
* `Adm` : admissibility of `(A, φ)` at `f`: `0 ≤ φ ≤ H`, the four-way cap at `f`, `Σ_r (g−Gw)₊ ≤ Kb`.
* `strip_ceiling_ge` : if every `f ∈ (0,1]` has an admissible pair with `F(1+λ) ≤ Val f`, then
  `F ≤ 3C` for every eventual cubic ceiling `a_j < C j³`.
* `strip_liminf` : `liminf |A ∩ [1,N]| / N^{1/3} ≤ (3/F)^{1/3}`.
This is a PARTIAL result; it does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41Strip

open Erdos41ZeroBridge Erdos41Dilation Erdos41Marginal Erdos41General Erdos41Reverse Erdos41RankVar
open Erdos41RankCap Erdos41StripBase Erdos41StripRow

/-- combined linear rank weight of a row. -/
noncomputable def Gw (d : ℕ) (lm : ℝ) (A φ : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  lm / 2 * g2 d φ r - gF d A r

/-- uncovered part of the price vector. -/
noncomputable def mis (d : ℕ) (lm : ℝ) (g : ℕ → ℝ) (A φ : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  max (g r - Gw d lm A φ r) 0

/-- normalized row value. -/
noncomputable def Val (d : ℕ) (lm H δ : ℝ) (g : ℕ → ℝ) (A φ : ℕ → ℕ → ℝ) (f : ℝ) : ℝ :=
  (2 * dsum d A + lm * dsum d φ - (Th2 d A + lm / 2 * Th2 d φ - cg g d) * f
      - cg (mis d lm g A φ) d) / DD d - lm * Pn d H δ

/-- admissibility of a pair of tables at the normalized top `f`. -/
def Adm (d : ℕ) (u lm H δ Kb : ℝ) (g : ℕ → ℝ) (A φ : ℕ → ℕ → ℝ) (f : ℝ) : Prop :=
  (∀ r s, 0 ≤ φ r s) ∧ (∀ r s, φ r s ≤ H) ∧
  (∀ r < d, ∀ s < d, φ r s * u * (pi d r + δ) ^ 3 ≤ 1 ∨ φ r s * u * (pi d s + δ) ^ 3 ≤ 1 ∨
      φ r s * u * ((pi d r + δ) ^ 3 + (pi d s + δ) ^ 3 - f) ≤ 1 ∨ φ r s * u * f ≤ 1) ∧
  ∑ r ∈ Finset.range d, mis d lm g A φ r ≤ Kb

theorem U_lin (a g h : ℕ → ℝ) (α : ℝ) (j d : ℕ) :
    U a (fun r => α * g r - h r) j d = α * U a g j d - U a h j d := by
  have : N a (fun r => α * g r - h r) j d = α * N a g j d - N a h j d := by
    simp only [N, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring
  simp only [U, this]; ring

theorem cg_eq (h : ℕ → ℝ) (d : ℕ) : cg h d = ∑ r ∈ Finset.range d, h r * al d r := by
  have := cg_closed h d
  rw [← eq_div_iff (P3_pos d).ne'] at this
  rw [this, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by unfold al; ring

theorem cg_nonneg_le (h : ℕ → ℝ) (d : ℕ) (hh : ∀ r, 0 ≤ h r) :
    0 ≤ cg h d ∧ cg h d ≤ ∑ r ∈ Finset.range d, h r := by
  rw [cg_eq]
  refine ⟨Finset.sum_nonneg fun r _ => mul_nonneg (hh r) (al_pos d r).le,
    Finset.sum_le_sum fun r hr => ?_⟩
  have := al_lt_one (Finset.mem_range.mp hr)
  nlinarith [hh r, al_pos d r]

theorem P3_sub_le (k : ℕ) (hk : 1 ≤ k) : w k * (P3 k - (k : ℝ) ^ 3) ≤ 5 * ((k : ℝ) ^ 2)⁻¹ := by
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold w P3
  rw [show ((k : ℝ) * (k + 1) * (k + 2) * (k + 3))⁻¹ * ((k : ℝ) * (k + 1) * (k + 2) - (k : ℝ) ^ 3) =
      (3 * (k : ℝ) ^ 2 + 2 * k) / ((k : ℝ) * (k + 1) * (k + 2) * (k + 3)) by field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  have : 5 * ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * (k + 1) * (k + 2) * (k + 3)) =
      5 * ((k + 1) * (k + 2) * (k + 3) / k) := by field_simp
  rw [this]
  rw [show (k + 1) * (k + 2) * (k + 3) / (k : ℝ) = k ^ 2 + 6 * k + 11 + 6 / k by field_simp; ring]
  have : 0 < 6 / (k : ℝ) := by positivity
  nlinarith

theorem w_le_inv_sq (k : ℕ) (hk : 1 ≤ k) : w k ≤ ((k : ℝ) ^ 2)⁻¹ := by
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold w
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (k : ℝ), mul_pos (by linarith : (0:ℝ) < k) (by linarith : (0:ℝ) < k)]

/-- **One row of the strip ledger.** -/
theorem row_total (a : ℕ → ℝ) {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k) (hk4 : 4 ≤ k)
    {u lm H δ Kb c C K₀ V F : ℝ} (g : ℕ → ℝ) (A φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hc : 0 < c) (hcC : c * C = 1) (hδ : 0 < δ) (hK₀ : 0 ≤ K₀)
    (hadm : Adm d u lm H δ Kb g A φ (c * a k / (k : ℝ) ^ 3))
    (hval : F * (1 + lm) ≤ Val d lm H δ g A φ (c * a k / (k : ℝ) ^ 3))
    (hs : ∀ p ∈ (Finset.Ico 1 k).offDiag, 0 < a p.1 + a k - a p.2)
    (hmono : ∀ i ∈ Finset.Ico 1 k, a i ≤ a k) (hak : c * a k ≤ (k : ℝ) ^ 3)
    (hpt : ∀ i ∈ Finset.Ico 1 k, c * a i ≤ (i : ℝ) ^ 3 ∨ c * a i * (u * H) ≤ (k : ℝ) ^ 3)
    (ha0 : ∀ p, 1 ≤ p → p < k → 0 ≤ a p)
    (hcube : ∀ p, 1 ≤ p → p < k → a p ≤ C * ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) + K₀)
    (hV0 : 0 ≤ V) (hV : 2 * lm * c * H ≤ V) :
    c * w k * (k : ℝ) ^ 3 * (F * (1 + lm)) + c ^ 2 * w k / DD d * (U a g k d - cg g d * a k)
      - w k / DD d * (Kb * (c * (P3 k - (k : ℝ) ^ 3) + c ^ 2 * K₀))
      ≤ ∑ p ∈ (Finset.Ico 1 k).offDiag, (a p.1 + a k - a p.2)⁻¹
        + (∑ x ∈ (Finset.Ico 1 k).offDiag, hl lm V (a x.1 + a x.2 - a k)) / 2 := by
  obtain ⟨hφ0, hφH, hcap, hKb⟩ := hadm
  have hk1 : 1 ≤ k := by omega
  have hX0 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have hD := DD_pos hd
  have hw := w_pos k hk1
  have f1 := fwd_row_gen a hd hk hk4 c A hs
  have r1 := pen_row3 a hd hk hk4 φ hu hlm hlmu hc hδ hφ0 hφH (f₀ := c * a k / (k : ℝ) ^ 3) hcap
    (by rw [div_mul_cancel₀ _ hX0.ne']) (by rw [div_mul_cancel₀ _ hX0.ne']) hmono hak hpt hV0 hV
  set m := mis d lm g A φ with hm
  have hm0 : ∀ r, 0 ≤ m r := fun r => le_max_right _ _
  -- U a g ≤ U a Gw + U a m
  have hU1 : U a g k d ≤ U a (fun r => Gw d lm A φ r + m r) k d :=
    U_mono a g _ k d ha0 fun r _ => by
      show g r ≤ Gw d lm A φ r + max (g r - Gw d lm A φ r) 0
      have := le_max_left (g r - Gw d lm A φ r) 0
      linarith
  rw [U_add] at hU1
  have hUG : U a (Gw d lm A φ) k d = lm / 2 * U a (g2 d φ) k d - U a (gF d A) k d :=
    U_lin a (g2 d φ) (gF d A) (lm / 2) k d
  have hUm := U_cube_le a m hk (fun r _ => hm0 r) hcube
  obtain ⟨hcg0, hcg1⟩ := cg_nonneg_le m d hm0
  have hP3 : (k : ℝ) ^ 3 ≤ P3 k := by
    unfold P3
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith [sq_nonneg (k : ℝ)]
  have hsm : ∑ r ∈ Finset.range d, m r ≤ Kb := hKb
  -- the key mismatch inequality
  have hU' : c ^ 2 * U a g k d - c * (k : ℝ) ^ 3 * cg m d - Kb * (c * (P3 k - (k : ℝ) ^ 3) + c ^ 2 * K₀)
      ≤ c ^ 2 * U a (Gw d lm A φ) k d := by
    have e1 : c ^ 2 * (C * cg m d * P3 k) = c * cg m d * P3 k := by
      linear_combination (c * cg m d * P3 k) * hcC
    have t1 : c * cg m d * (P3 k - (k : ℝ) ^ 3) ≤ c * Kb * (P3 k - (k : ℝ) ^ 3) := by
      have := mul_le_mul_of_nonneg_left (hcg1.trans hsm) hc.le
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have t2 : c ^ 2 * (K₀ * ∑ r ∈ Finset.range d, m r) ≤ c ^ 2 * (K₀ * Kb) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsm hK₀) (sq_nonneg c)
    have t3 : c ^ 2 * U a m k d ≤ c ^ 2 * (C * cg m d * P3 k + K₀ * ∑ r ∈ Finset.range d, m r) :=
      mul_le_mul_of_nonneg_left hUm (sq_nonneg c)
    have t4 := mul_le_mul_of_nonneg_left hU1 (sq_nonneg c)
    nlinarith
  -- expand the normalized value
  set f := c * a k / (k : ℝ) ^ 3 with hf
  have hcf : c * (k : ℝ) ^ 3 * f = c ^ 2 * a k := by rw [hf]; field_simp
  have hVal : c * w k * (k : ℝ) ^ 3 * Val d lm H δ g A φ f =
      w k / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d A + lm * c * (k : ℝ) ^ 3 * dsum d φ
        - c ^ 2 * (Th2 d A + lm / 2 * Th2 d φ - cg g d) * a k - c * (k : ℝ) ^ 3 * cg m d)
        - w k * (k : ℝ) ^ 3 * (lm * c * Pn d H δ) := by
    unfold Val
    rw [← hm, hf]
    field_simp
  have hPn : (k : ℝ) ^ 3 * (lm * c * (2 * H + H ^ 2) / (2 * δ ^ 2 * ((d : ℝ) + 2))) / 2 =
      (k : ℝ) ^ 3 * (lm * c * Pn d H δ) := by
    unfold Pn; field_simp; ring
  have hv := mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ c * w k * (k : ℝ) ^ 3)
  have hwD : 0 ≤ w k / DD d := by positivity
  have hU'' := mul_le_mul_of_nonneg_left hU' hwD
  rw [hUG] at hU''
  have e3 : w k / DD d * (c ^ 2 * (lm / 2 * U a (g2 d φ) k d - U a (gF d A) k d)) =
      w k * lm / DD d * (c ^ 2 * U a (g2 d φ) k d) / 2 - w k / DD d * (c ^ 2 * U a (gF d A) k d) := by
    ring
  have e4 : w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k))
      = w k / DD d * (2 * lm * c * (k : ℝ) ^ 3 * dsum d φ) + w k * lm / DD d * (c ^ 2 * U a (g2 d φ) k d)
        - w k / DD d * (lm * c ^ 2 * Th2 d φ * a k) := by ring
  have e5 : w k / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d A - c ^ 2 * (Th2 d A * a k + U a (gF d A) k d))
      = w k / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d A) - w k / DD d * (c ^ 2 * Th2 d A * a k)
        - w k / DD d * (c ^ 2 * U a (gF d A) k d) := by ring
  have e6 : w k / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d A + lm * c * (k : ℝ) ^ 3 * dsum d φ
        - c ^ 2 * (Th2 d A + lm / 2 * Th2 d φ - cg g d) * a k - c * (k : ℝ) ^ 3 * cg m d)
      = w k / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d A) + w k / DD d * (2 * lm * c * (k : ℝ) ^ 3 * dsum d φ) / 2
        - w k / DD d * (c ^ 2 * Th2 d A * a k) - w k / DD d * (lm * c ^ 2 * Th2 d φ * a k) / 2
        + w k / DD d * (c ^ 2 * cg g d * a k) - w k / DD d * (c * (k : ℝ) ^ 3 * cg m d) := by ring
  have e7 : c ^ 2 * w k / DD d * (U a g k d - cg g d * a k) =
      w k / DD d * (c ^ 2 * U a g k d) - w k / DD d * (c ^ 2 * cg g d * a k) := by ring
  have e8 : w k / DD d * (c ^ 2 * U a g k d - c * (k : ℝ) ^ 3 * cg m d
      - Kb * (c * (P3 k - (k : ℝ) ^ 3) + c ^ 2 * K₀)) = w k / DD d * (c ^ 2 * U a g k d)
        - w k / DD d * (c * (k : ℝ) ^ 3 * cg m d) - w k / DD d * (Kb * (c * (P3 k - (k : ℝ) ^ 3) + c ^ 2 * K₀)) := by
    ring
  have e9 : w k * (k : ℝ) ^ 3 * (lm * c * (2 * H + H ^ 2) / (2 * δ ^ 2 * ((d : ℝ) + 2))) / 2 =
      w k * ((k : ℝ) ^ 3 * (lm * c * Pn d H δ)) := by rw [← hPn]; ring
  have e10 : w k * (k : ℝ) ^ 3 * (lm * c * Pn d H δ) = w k * ((k : ℝ) ^ 3 * (lm * c * Pn d H δ)) := by ring
  rw [e8, e3] at hU''
  rw [e4] at r1
  rw [e5] at f1
  rw [hVal, e6] at hv
  rw [e7]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Strip ceiling theorem.** -/
theorem strip_ceiling_ge {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) {u lm H δ Kb F G : ℝ} (g : ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hδ : 0 < δ) (hH : 0 ≤ H) (hKb : 0 ≤ Kb)
    (hG : ∀ r, |g r| ≤ G)
    (hrow : ∀ f : ℝ, 0 < f → f ≤ 1 → ∃ B φ : ℕ → ℕ → ℝ,
        Adm d u lm H δ Kb g B φ f ∧ F * (1 + lm) ≤ Val d lm H δ g B φ f)
    {C : ℝ} (hC : 0 < C) {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    F ≤ 3 * C := by
  by_contra hlt
  push Not at hlt
  have hD := DD_pos hd
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  set c := C⁻¹ with hcd
  have hc0 : 0 < c := inv_pos.mpr hC
  have hcC : c * C = 1 := inv_mul_cancel₀ hC.ne'
  set V := 2 * lm * c * H with hVd
  have hV0 : 0 ≤ V := by positivity
  set L := j₀ + d + 4 + ⌈c * (rank A j₀ : ℝ) * (u * H)⌉₊ with hLdef
  have hL1 : 1 ≤ L := by omega
  set a : ℕ → ℝ := fun i => (rank A i : ℝ) with ha
  set K₀ : ℝ := a j₀ with hK₀d
  have hK₀ : 0 ≤ K₀ := Nat.cast_nonneg _
  set K₁ := ((L : ℝ) + 3) * w L * rank A L with hK1
  set Km := c ^ 2 / DD d * (d * ((C + K₁) * G)) with hKm
  set Ke := Kb / DD d * c * 10 + Kb / DD d * c ^ 2 * K₀ * 2 with hKe
  set K := (1 + Real.log (2 * C)) + lm * (1 + Real.log C) + V + Km + Ke
    + c * (F * (1 + lm)) * (L + 12) with hK
  set γ := c * (F * (1 + lm)) - 3 * (1 + lm) with hγd
  have hγ : 0 < γ := by
    rw [hγd, sub_pos]
    have h1 : 3 < c * F := by
      have := mul_lt_mul_of_pos_left hlt hc0
      calc (3 : ℝ) = c * (3 * C) := by linear_combination (-3) * hcC
        _ < c * F := this
    have h2 : 0 < 1 + lm := by linarith
    nlinarith
  obtain ⟨M, hM1, hM2⟩ := ((hsum_tendsto.eventually_ge_atTop ((|K| + 1) / γ)).and
    (eventually_ge_atTop L)).exists
  have hM : 1 ≤ M := by omega
  have hrM := (rank_mem hA M).2
  have hceilM := hceil M (by omega)
  have hceil' : ∀ j ≥ L, c * (rank A j : ℝ) ≤ (j : ℝ) ^ 3 := fun j hj => by
    have h1 := mul_le_mul_of_nonneg_left (hceil j (by omega)).le hc0.le
    calc _ ≤ _ := h1
      _ = (j : ℝ) ^ 3 := by rw [← mul_assoc, hcC, one_mul]
  have hpt : ∀ k ≥ L, ∀ i ∈ Finset.Ico 1 k,
      c * (rank A i : ℝ) ≤ (i : ℝ) ^ 3 ∨ c * (rank A i : ℝ) * (u * H) ≤ (k : ℝ) ^ 3 := by
    intro k hk i hi
    rw [Finset.mem_Ico] at hi
    by_cases hij : j₀ ≤ i
    · left
      have h1 := mul_le_mul_of_nonneg_left (hceil i hij).le hc0.le
      calc _ ≤ _ := h1
        _ = (i : ℝ) ^ 3 := by rw [← mul_assoc, hcC, one_mul]
    · right
      push Not at hij
      have hr : (rank A i : ℝ) ≤ rank A j₀ := by exact_mod_cast rank_le hA hi.1 hij.le
      have h1 : c * (rank A i : ℝ) * (u * H) ≤ c * (rank A j₀ : ℝ) * (u * H) := by
        have : 0 ≤ u * H := by positivity
        gcongr
      have h2 : c * (rank A j₀ : ℝ) * (u * H) ≤ (⌈c * (rank A j₀ : ℝ) * (u * H)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h3 : (⌈c * (rank A j₀ : ℝ) * (u * H)⌉₊ : ℝ) ≤ (k : ℝ) := by
        have : ⌈c * (rank A j₀ : ℝ) * (u * H)⌉₊ ≤ k := by omega
        exact_mod_cast this
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have h4 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        calc (k : ℝ) = k * 1 := by ring
          _ ≤ k * k ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hk1) (by linarith)
          _ = k ^ 3 := by ring
      linarith
  have ha0 : ∀ p, 0 ≤ a p := fun p => Nat.cast_nonneg _
  have hmono : ∀ p q, 1 ≤ p → p ≤ q → a p ≤ a q := fun p q hp hpq => by
    show (rank A p : ℝ) ≤ rank A q; exact_mod_cast rank_le hA hp hpq
  have hcube : ∀ p, 1 ≤ p → a p ≤ C * ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) + K₀ := by
    intro p hp
    have hP : 0 ≤ C * ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) := by positivity
    by_cases hpj : j₀ ≤ p
    · have h1 := hceil p hpj
      have h2 : (p : ℝ) ^ 3 ≤ (p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2) := by
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
        nlinarith [sq_nonneg (p : ℝ)]
      have h3 := mul_le_mul_of_nonneg_left h2 hC.le
      show (rank A p : ℝ) ≤ _
      linarith
    · push Not at hpj
      have := hmono p j₀ hp hpj.le
      linarith
  have hposF : ∀ j ∈ Finset.Icc L M, ∀ p ∈ (Finset.Ico 1 j).offDiag, 0 < a p.1 + a j - a p.2 := by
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
  -- choose the tables row by row
  have hch : ∀ k : ℕ, ∃ B φ : ℕ → ℕ → ℝ, L ≤ k →
      Adm d u lm H δ Kb g B φ (c * a k / (k : ℝ) ^ 3) ∧
        F * (1 + lm) ≤ Val d lm H δ g B φ (c * a k / (k : ℝ) ^ 3) := by
    intro k
    by_cases hk : L ≤ k
    · have hk1 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hak1 : (1 : ℝ) ≤ a k := by
        show (1 : ℝ) ≤ (rank A k : ℝ); exact_mod_cast (rank_mem hA k).2
      have hpos : 0 < c * a k / (k : ℝ) ^ 3 := by positivity
      have hle : c * a k / (k : ℝ) ^ 3 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hceil' k hk
      obtain ⟨B, φ, h1, h2⟩ := hrow _ hpos hle
      exact ⟨B, φ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h => absurd h hk⟩
  choose Bk φk hBk using hch
  have hrowk : ∀ k ∈ Finset.Icc L M,
      c * (F * (1 + lm)) * ((k : ℝ) ^ 3 * w k) + c ^ 2 / DD d * (w k * U a g k d)
        - c ^ 2 / DD d * cg g d * (w k * a k) - Kb / DD d * c * (w k * (P3 k - (k : ℝ) ^ 3))
        - Kb / DD d * c ^ 2 * K₀ * w k
      ≤ ∑ p ∈ (Finset.Ico 1 k).offDiag, (a p.1 + a k - a p.2)⁻¹
        + (∑ x ∈ (Finset.Ico 1 k).offDiag, hl lm V (a x.1 + a x.2 - a k)) / 2 := by
    intro k hk
    have hkL := (Finset.mem_Icc.mp hk).1
    obtain ⟨hadm, hval⟩ := hBk k hkL
    refine le_trans (le_of_eq (by ring)) (row_total a hd (by omega) (by omega) g (Bk k) (φk k) hu
      hlm hlmu hc0 hcC hδ hK₀ hadm hval (hposF k hk)
      (fun i hi => hmono i k (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le) (hceil' k hkL)
      (hpt k hkL) (fun p _ _ => ha0 p) (fun p hp _ => hcube p hp) hV0 le_rfl)
  have hS := Finset.sum_le_sum hrowk
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hS
  -- upper side: packing
  have hupF : ∑ k ∈ Finset.Icc L M, ∑ p ∈ (Finset.Ico 1 k).offDiag, (a p.1 + a k - a p.2)⁻¹
      ≤ ∑ x ∈ T M, ((sv A x : ℤ) : ℝ)⁻¹ := by
    have e : ∀ k ∈ Finset.Icc L M, ∑ p ∈ (Finset.Ico 1 k).offDiag, (a p.1 + a k - a p.2)⁻¹ =
        ∑ b ∈ (Finset.Ico 1 k).offDiag, ((sv A ⟨k, b⟩ : ℤ) : ℝ)⁻¹ := fun k _ =>
      Finset.sum_congr rfl fun b _ => by simp only [sv, a]; push_cast; ring_nf
    rw [Finset.sum_congr rfl e, T, Finset.sum_sigma]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢; omega) (fun j hj _ => Finset.sum_nonneg fun b hb => ?_)
    have hm : (⟨j, b⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ T M := by
      rw [T, Finset.mem_sigma]; exact ⟨hj, hb⟩
    have h2 := (sv_bounds hA hm).1
    have : (0 : ℝ) < ((sv A ⟨j, b⟩ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < sv A ⟨j, b⟩)
    positivity
  have hupR : ∑ k ∈ Finset.Icc L M,
      (∑ x ∈ (Finset.Ico 1 k).offDiag, hl lm V (a x.1 + a x.2 - a k)) / 2
      ≤ ∑ x ∈ R M, hl lm V ((rv A x : ℤ) : ℝ) := by
    rw [R_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j _ _ => div_nonneg (Finset.sum_nonneg fun b _ => hl_nonneg hlm hV0) (by norm_num))
  have hp := packing_rev h3 hA M hlm hV0
  have hup1 : hsum (2 * rank A M) ≤ 3 * hsum M + (1 + Real.log (2 * C)) :=
    hsum_cubic (by omega) hM (by positivity) (by push_cast; nlinarith)
  have hup2 : hsum (rank A M) ≤ 3 * hsum M + (1 + Real.log C) :=
    hsum_cubic (by omega) hM hC hceilM.le
  have hup2' := mul_le_mul_of_nonneg_left hup2 hlm
  -- lower side
  have hend : (M : ℝ) * w M * rank A M ≤ C := by
    have hMw : 0 ≤ (M : ℝ) * w M := mul_nonneg (Nat.cast_nonneg _) (w_pos M hM).le
    have h1 := M_w_le M hM
    have h2 : (M : ℝ) * w M * rank A M ≤ (M : ℝ) * w M * (C * (M : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hceilM.le hMw
    have h3 : (M : ℝ) * w M * (C * (M : ℝ) ^ 3) = C * ((M : ℝ) * w M * (M : ℝ) ^ 3) := by ring
    have h4 := mul_le_mul_of_nonneg_left h1 hC.le
    linarith
  have hmarg := (abs_le.mp (Erdos41D4.common_marginal_loc a g (G := G) (A := a M)
    (AL := a L) (L := L) (M := M) hG
    (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p M h1 h2)
    (fun p h1 h2 => by rw [abs_of_nonneg (ha0 p)]; exact hmono p L h1 h2.le) (by omega) hM2 d
    (by omega))).1
  have hmarg' : -(d * ((C + K₁) * G)) ≤ ∑ j ∈ Finset.Icc L M, w j * U a g j d
      - cg g d * ∑ j ∈ Finset.Icc L M, w j * a j := by
    have : d * (((M : ℝ) * w M * a M + ((L : ℝ) + 3) * w L * a L) * G) ≤ d * ((C + K₁) * G) := by
      rw [hK1]; gcongr
    linarith
  have hmarg'' := mul_le_mul_of_nonneg_left hmarg' (by positivity : 0 ≤ c ^ 2 / DD d)
  have herr1 : ∑ k ∈ Finset.Icc L M, w k * (P3 k - (k : ℝ) ^ 3) ≤ 10 := by
    calc _ ≤ ∑ k ∈ Finset.Icc L M, 5 * ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun k hk => P3_sub_le k (by have := (Finset.mem_Icc.mp hk).1; omega)
      _ ≤ ∑ k ∈ Finset.Icc 1 M, 5 * ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ => by positivity)
      _ = 5 * ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 5 * 2 := by have := sum_inv_sq_le_two M; linarith
      _ = 10 := by norm_num
  have herr2 : ∑ k ∈ Finset.Icc L M, w k ≤ 2 := by
    calc _ ≤ ∑ k ∈ Finset.Icc L M, ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun k hk => w_le_inv_sq k (by have := (Finset.mem_Icc.mp hk).1; omega)
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ => by positivity)
      _ ≤ 2 := sum_inv_sq_le_two M
  have hE1 := mul_le_mul_of_nonneg_left herr1 (by positivity : 0 ≤ Kb / DD d * c)
  have hE2 := mul_le_mul_of_nonneg_left herr2 (mul_nonneg (mul_nonneg (div_nonneg hKb hD.le) (sq_nonneg c)) hK₀)
  have hcube_w := mul_le_mul_of_nonneg_left (sum_cube_w_ge M L hL1)
    (by have : 0 < F := lt_trans (by positivity) hlt
        positivity : 0 ≤ c * (F * (1 + lm)))
  have hsplit : c ^ 2 / DD d * ∑ k ∈ Finset.Icc L M, w k * U a g k d
      - c ^ 2 / DD d * cg g d * ∑ k ∈ Finset.Icc L M, w k * a k =
      c ^ 2 / DD d * (∑ j ∈ Finset.Icc L M, w j * U a g j d
        - cg g d * ∑ j ∈ Finset.Icc L M, w j * a j) := by ring
  rw [div_le_iff₀ hγ] at hM1
  have hfin : γ * hsum M ≤ K := by
    rw [hγd, hK, hKm, hKe]
    linarith
  linarith [le_abs_self K]

/-- **End-to-end strip bound.** -/
theorem strip_liminf (A : Set ℕ) (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) {u lm H δ Kb F G : ℝ} (g : ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hδ : 0 < δ) (hH : 0 ≤ H) (hKb : 0 ≤ Kb)
    (hG : ∀ r, |g r| ≤ G) (hF : 0 < F)
    (hrow : ∀ f : ℝ, 0 < f → f ≤ 1 → ∃ B φ : ℕ → ℕ → ℝ,
        Adm d u lm H δ Kb g B φ f ∧ F * (1 + lm) ≤ Val d lm H δ g B φ f) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (3 / F : ℝ) ^ (1/3 : ℝ) :=
  liminf_le_of_ceiling hA hF fun _ hC _ hceil =>
    strip_ceiling_ge h3 hA hd g hu hlm hlmu hδ hH hKb hG hrow hC hceil

end Erdos41Strip
