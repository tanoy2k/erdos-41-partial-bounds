import Erdos41StripBase

/-!
# Erdős Problem #41: generic row lemmas for the strip ledger

* `fwd_row_gen` : forward row with an ARBITRARY rank slope table `A` (tangent `τ = c A(r,s)/k³`).
* `pen_branch`, `cap_or_pen` : the reverse cap with the strip alternatives
  `φ u ((π_r+δ)³ + (π_s+δ)³ − f₀) ≤ 1` and `φ u f₀ ≤ 1`, valid when `f₀ = c a_k / k³`.
* `pen_row3` : `Erdos41RankCap.pen_row` with the three-way cap.
This is a PARTIAL result; it does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41StripRow

open Erdos41ZeroBridge Erdos41Dilation Erdos41Marginal Erdos41General Erdos41Reverse Erdos41RankVar
open Erdos41RankCap

/-- forward rank coefficient for a general table: `gF r = Σ_s (A(r,s)² − A(s,r)²)` (extended by 0). -/
noncomputable def gF (d : ℕ) (A : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ Finset.range d, (th d A r s ^ 2 - th d A s r ^ 2)

theorem sum_offDiag_linF {d : ℕ} (A : ℕ → ℕ → ℝ) (S : Finset ℕ) (hS : S.card = d) (a : ℕ → ℝ) :
    ∑ x ∈ S.offDiag, th d A (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2) =
      ∑ p ∈ S, gF d A (rk S p) * a p := by
  rw [offDiag_sum_eq S (fun x => th d A (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2))
    (fun i => by simp)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun p q => th d A (rk S p) (rk S q) ^ 2 * a q)]
  have h1 : ∀ p ∈ S, ∑ q ∈ S, th d A (rk S p) (rk S q) ^ 2 * a p =
      a p * ∑ s ∈ Finset.range d, th d A (rk S p) s ^ 2 := by
    intro p _
    rw [← Finset.sum_mul, Erdos41D4.sum_rk S (fun s => th d A (rk S p) s ^ 2), hS]; ring
  have h2 : ∀ q ∈ S, ∑ p ∈ S, th d A (rk S p) (rk S q) ^ 2 * a q =
      a q * ∑ s ∈ Finset.range d, th d A s (rk S q) ^ 2 := by
    intro q _
    rw [← Finset.sum_mul, Erdos41D4.sum_rk S (fun s => th d A s (rk S q) ^ 2), hS]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [gF, Finset.sum_sub_distrib]; ring

/-- **Generic forward row lemma.** Any real slope table `A`, any `c`. -/
theorem fwd_row_gen (a : ℕ → ℝ) {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k) (hk4 : 4 ≤ k) (c : ℝ)
    (A : ℕ → ℕ → ℝ) (hs : ∀ p ∈ (Finset.Ico 1 k).offDiag, 0 < a p.1 + a k - a p.2) :
    w k / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d A
        - c ^ 2 * (Th2 d A * a k + U a (gF d A) k d))
      ≤ ∑ p ∈ (Finset.Ico 1 k).offDiag, (a p.1 + a k - a p.2)⁻¹ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  obtain ⟨hr0, hr1⟩ := row_factor (m + 3) hk4
  set J : ℝ := ((m + 3 : ℕ) : ℝ) with hJ
  set ρ := J ^ 6 * w (m + 3) / ((J - 1) * (J - 2)) with hρ
  set X := J ^ 3 with hX
  have hJ0 : (0 : ℝ) < J := by rw [hJ]; positivity
  have hX0 : 0 < X := by positivity
  set T := Finset.Ico 1 (m + 3) with hTdef
  have hTc : T.card = m + 2 := by simp [hTdef]
  have hmix := Erdos41D4.pair_mixture T e (fun p => (a p.1 + a (m + 3) - a p.2)⁻¹)
  rw [hTc, show m + 2 - 2 = m by omega] at hmix
  have hc2 : (0 : ℝ) < (m.choose e : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hD := DD_pos hd
  have hterm : ∀ S ∈ T.powersetCard (e + 2), ∀ x ∈ S.offDiag,
      ρ * (2 * (c * th (e + 2) A (rk S x.1) (rk S x.2) / X)
        - (c * th (e + 2) A (rk S x.1) (rk S x.2) / X) ^ 2 * (a x.1 + a (m + 3) - a x.2))
        ≤ (a x.1 + a (m + 3) - a x.2)⁻¹ := by
    intro S hS x hx
    rw [Finset.mem_powersetCard] at hS
    have hxT : x ∈ T.offDiag := by
      rw [Finset.mem_offDiag] at hx ⊢; exact ⟨hS.1 hx.1, hS.1 hx.2.1, hx.2.2⟩
    have hp := hs x hxT
    set τ := c * th (e + 2) A (rk S x.1) (rk S x.2) / X
    set y := a x.1 + a (m + 3) - a x.2
    have ht : 2 * τ - τ ^ 2 * y ≤ y⁻¹ := by
      have e1 : y⁻¹ - (2 * τ - τ ^ 2 * y) = (1 - τ * y) ^ 2 / y := by field_simp; ring
      have : 0 ≤ (1 - τ * y) ^ 2 / y := div_nonneg (sq_nonneg _) hp.le
      linarith
    calc ρ * (2 * τ - τ ^ 2 * y) ≤ ρ * y⁻¹ := mul_le_mul_of_nonneg_left ht hr0
      _ ≤ y⁻¹ := mul_le_of_le_one_left (inv_pos.mpr hp).le hr1
  set old := fun (S : Finset ℕ) => ρ / X ^ 2 * (2 * X * c * dsum (e + 2) A
        - c ^ 2 * a (m + 3) * Th2 (e + 2) A - c ^ 2 * (∑ p ∈ S, gF (e + 2) A (rk S p) * a p))
    with hold
  have hS : ∀ S ∈ T.powersetCard (e + 2),
      old S ≤ ∑ x ∈ S.offDiag, (a x.1 + a (m + 3) - a x.2)⁻¹ := by
    intro S hSm
    have hcard := (Finset.mem_powersetCard.mp hSm).2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (hterm S hSm))
    have e1 : ∀ x ∈ S.offDiag,
        ρ * (2 * (c * th (e + 2) A (rk S x.1) (rk S x.2) / X)
          - (c * th (e + 2) A (rk S x.1) (rk S x.2) / X) ^ 2 * (a x.1 + a (m + 3) - a x.2)) =
        ρ / X ^ 2 * (2 * X * c * th (e + 2) A (rk S x.1) (rk S x.2)
          - c ^ 2 * a (m + 3) * th (e + 2) A (rk S x.1) (rk S x.2) ^ 2
          - c ^ 2 * (th (e + 2) A (rk S x.1) (rk S x.2) ^ 2 * (a x.1 - a x.2))) := by
      intro x _; field_simp; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_offDiag_linF A S hcard a,
      sum_offDiag_rk S hcard (fun r s => th (e + 2) A r s) (th_diag _ _),
      sum_offDiag_rk S hcard (fun r s => th (e + 2) A r s ^ 2) (fun r => by simp [th_diag]),
      th_sum]
    rfl
  have hsum := Finset.sum_le_sum hS
  rw [hmix] at hsum
  have hO : ∑ S ∈ T.powersetCard (e + 2), old S = ρ / X ^ 2 *
      (((m + 2).choose (e + 2) : ℝ) * (2 * X * c * dsum (e + 2) A)
        - ((m + 2).choose (e + 2) : ℝ) * (c ^ 2 * a (m + 3) * Th2 (e + 2) A)
        - c ^ 2 * N a (gF (e + 2) A) (m + 3) (e + 2)) := by
    rw [hold]; simp only
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.sum_const, ← Finset.mul_sum, Finset.card_powersetCard, hTc, nsmul_eq_mul, nsmul_eq_mul]
    rfl
  rw [hO] at hsum
  have hU : U a (gF (e + 2) A) (m + 3) (e + 2) =
      N a (gF (e + 2) A) (m + 3) (e + 2) / ((m + 2).choose (e + 2) : ℝ) := by simp [U]
  rw [hU]
  have hrat := choose_ratio e m
  have hJ1' : J - 1 = (m : ℝ) + 2 := by rw [hJ]; push_cast; ring
  have hJ2 : J - 2 = (m : ℝ) + 1 := by rw [hJ]; push_cast; ring
  rw [hJ1', hJ2] at hρ
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hc4e : ((m + 2).choose (e + 2) : ℝ) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose e : ℝ) / DD (e + 2) := by
    rw [eq_div_iff hD.ne']; linarith
  rw [hc4e] at hsum
  rw [← mul_le_mul_iff_of_pos_left hc2]
  refine le_trans (le_of_eq ?_) hsum
  rw [hρ, hc4e, show J ^ 6 = X ^ 2 by rw [hX]; ring]
  have := hD.ne'
  have := hc2.ne'
  have := hX0.ne'
  field_simp
  ring

/-- the penalty branch of `one_index`, without any cap hypothesis. -/
theorem pen_branch {lm c H δ q s ak X x π Qo : ℝ} (hlm : 0 ≤ lm) (hc : 0 < c)
    (hδ : 0 < δ) (hX1 : 1 ≤ X) (hq0 : 0 ≤ q) (hqH : q ≤ H) (hs : 0 < s) (hsak : s ≤ ak)
    (hak : c * ak ≤ X) (hQo : 0 ≤ Qo) (hx : π + δ < x) (hπ : 0 ≤ π) :
    lm * (2 * (c * q / X) + (c * q / X) ^ 2 * s) ≤
        lm * c * (2 * H + H ^ 2) / (δ ^ 2 * X) * ((x - π) ^ 2 + Qo) := by
  have hX0 : 0 < X := by linarith
  have hd : δ ^ 2 ≤ (x - π) ^ 2 := by nlinarith
  have hH0 : 0 ≤ H := hq0.trans hqH
  have hP : lm * c * (2 * H + H ^ 2) / X ≤
      lm * c * (2 * H + H ^ 2) / (δ ^ 2 * X) * ((x - π) ^ 2 + Qo) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ lm * c * (2 * H + H ^ 2) := by positivity
    have : δ ^ 2 ≤ (x - π) ^ 2 + Qo := by linarith
    calc lm * c * (2 * H + H ^ 2) / X * (δ ^ 2 * X) = lm * c * (2 * H + H ^ 2) * δ ^ 2 := by
          field_simp
      _ ≤ lm * c * (2 * H + H ^ 2) * ((x - π) ^ 2 + Qo) := mul_le_mul_of_nonneg_left this h0
  refine le_trans ?_ hP
  have hτ : c * q / X ≤ c * H / X := by gcongr
  have hτ0 : 0 ≤ c * q / X := by positivity
  have h2 : (c * q / X) ^ 2 * s ≤ (c * H / X) ^ 2 * ak := by
    have := pow_le_pow_left₀ hτ0 hτ 2
    exact mul_le_mul this hsak hs.le (by positivity)
  have h3 : (c * H / X) ^ 2 * ak ≤ c * H ^ 2 / X := by
    have e : (c * H / X) ^ 2 * ak = H ^ 2 * c * (c * ak) / X ^ 2 := by ring
    rw [e, div_le_div_iff₀ (by positivity) hX0]
    have : H ^ 2 * c * (c * ak) ≤ H ^ 2 * c * X := mul_le_mul_of_nonneg_left hak (by positivity)
    nlinarith
  have e2 : lm * c * (2 * H + H ^ 2) / X = lm * (2 * (c * H / X) + c * H ^ 2 / X) := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (by linarith) hlm

/-- **three-way cap or penalty** for one reverse pair `(i, j)` below the top `k`. -/
theorem cap_or_pen {u lm c H δ q ai aj ak X x₁ x₂ π₁ π₂ Q₁ Q₂ f₀ : ℝ} (hu : 0 < u) (hlm : 0 ≤ lm)
    (hc : 0 < c) (hδ : 0 < δ) (hX1 : 1 ≤ X) (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂) (hq0 : 0 ≤ q)
    (hqH : q ≤ H)
    (hcap : q * u * (π₁ + δ) ^ 3 ≤ 1 ∨ q * u * (π₂ + δ) ^ 3 ≤ 1 ∨
      q * u * ((π₁ + δ) ^ 3 + (π₂ + δ) ^ 3 - f₀) ≤ 1 ∨ q * u * f₀ ≤ 1)
    (hs : 0 < ai + aj - ak) (hak : c * ak ≤ X) (hf₀ : f₀ * X ≤ c * ak) (hf₁ : c * ak ≤ f₀ * X)
    (hpt1 : c * ai ≤ x₁ ^ 3 * X ∨ c * ai * (u * H) ≤ X)
    (hpt2 : c * aj ≤ x₂ ^ 3 * X ∨ c * aj * (u * H) ≤ X)
    (hQ1 : Q₁ = (x₁ - π₁) ^ 2) (hQ2 : Q₂ = (x₂ - π₂) ^ 2) (hai : ai ≤ ak) (haj : aj ≤ ak)
    (hπ1 : 0 ≤ π₁) (hπ2 : 0 ≤ π₂) :
    c * q / X * u * (ai + aj - ak) ≤ 1 ∨
      lm * (2 * (c * q / X) + (c * q / X) ^ 2 * (ai + aj - ak)) ≤
        lm * c * (2 * H + H ^ 2) / (δ ^ 2 * X) * (Q₁ + Q₂) := by
  have hX0 : 0 < X := by linarith
  have hQ1' : 0 ≤ Q₁ := by rw [hQ1]; exact sq_nonneg _
  have hQ2' : 0 ≤ Q₂ := by rw [hQ2]; exact sq_nonneg _
  rcases hcap with hc1 | hc1 | hc3 | hc4
  · have := one_index (lm := lm) (x := x₁) (Qo := Q₂) (ai := ai) (ak := ak) hu hlm hc hδ hX1 hx1
      hq0 hqH hc1 hs (by linarith) (by linarith) hak hpt1 hQ2'
    rw [hQ1]; exact this
  · have := one_index (lm := lm) (x := x₂) (Qo := Q₁) (ai := aj) (ak := ak) hu hlm hc hδ hX1 hx2
      hq0 hqH hc1 hs (by linarith) (by linarith) hak hpt2 hQ1'
    rcases this with h | h
    · exact Or.inl h
    · right; rw [hQ2, add_comm Q₁]; exact h
  · by_cases h1 : x₁ ≤ π₁ + δ
    · by_cases h2 : x₂ ≤ π₂ + δ
      · left
        have e : c * q / X * u * (ai + aj - ak) = q * u * (c * (ai + aj - ak)) / X := by ring
        rw [e, div_le_one hX0]
        have hqu : 0 ≤ q * u := mul_nonneg hq0 hu.le
        rcases hpt1 with p1 | p1
        · rcases hpt2 with p2 | p2
          · have c1 : x₁ ^ 3 ≤ (π₁ + δ) ^ 3 := pow_le_pow_left₀ hx1 h1 3
            have c2 : x₂ ^ 3 ≤ (π₂ + δ) ^ 3 := pow_le_pow_left₀ hx2 h2 3
            have hcs : c * (ai + aj - ak) ≤ ((π₁ + δ) ^ 3 + (π₂ + δ) ^ 3 - f₀) * X := by
              nlinarith
            calc q * u * (c * (ai + aj - ak)) ≤ q * u * (((π₁ + δ) ^ 3 + (π₂ + δ) ^ 3 - f₀) * X) :=
                  mul_le_mul_of_nonneg_left hcs hqu
              _ = (q * u * ((π₁ + δ) ^ 3 + (π₂ + δ) ^ 3 - f₀)) * X := by ring
              _ ≤ 1 * X := mul_le_mul_of_nonneg_right hc3 hX0.le
              _ = X := one_mul X
          · have hca : c * (ai + aj - ak) ≤ c * aj := by nlinarith
            calc q * u * (c * (ai + aj - ak)) ≤ q * u * (c * aj) := mul_le_mul_of_nonneg_left hca hqu
              _ = q * (u * (c * aj)) := by ring
              _ ≤ H * (u * (c * aj)) := mul_le_mul_of_nonneg_right hqH (by
                  have : 0 ≤ c * aj := by nlinarith
                  positivity)
              _ = c * aj * (u * H) := by ring
              _ ≤ X := p2
        · have hca : c * (ai + aj - ak) ≤ c * ai := by nlinarith
          calc q * u * (c * (ai + aj - ak)) ≤ q * u * (c * ai) := mul_le_mul_of_nonneg_left hca hqu
            _ = q * (u * (c * ai)) := by ring
            _ ≤ H * (u * (c * ai)) := mul_le_mul_of_nonneg_right hqH (by
                have : 0 ≤ c * ai := by nlinarith
                positivity)
            _ = c * ai * (u * H) := by ring
            _ ≤ X := p1
      · right
        push Not at h2
        have := pen_branch (lm := lm) (H := H) (q := q) (Qo := Q₁) (x := x₂) (π := π₂) hlm hc hδ hX1
          hq0 hqH hs (by linarith) hak hQ1' h2 hπ2
        rw [hQ2, add_comm Q₁]; exact this
    · right
      push Not at h1
      have := pen_branch (lm := lm) (H := H) (q := q) (Qo := Q₂) (x := x₁) (π := π₁) hlm hc hδ hX1
        hq0 hqH hs (by linarith) hak hQ2' h1 hπ1
      rw [hQ1]; exact this
  · left
    have e : c * q / X * u * (ai + aj - ak) = q * u * (c * (ai + aj - ak)) / X := by ring
    rw [e, div_le_one hX0]
    have hqu : 0 ≤ q * u := mul_nonneg hq0 hu.le
    have hcs : c * (ai + aj - ak) ≤ f₀ * X := by nlinarith
    calc q * u * (c * (ai + aj - ak)) ≤ q * u * (f₀ * X) := mul_le_mul_of_nonneg_left hcs hqu
      _ = (q * u * f₀) * X := by ring
      _ ≤ 1 * X := mul_le_mul_of_nonneg_right hc4 hX0.le
      _ = X := one_mul X

/-- **Penalized reverse row lemma with the strip cap** (third alternative uses `f₀ ≤ c a_k / k³`). -/
theorem pen_row3 (a : ℕ → ℝ) {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k) (hk4 : 4 ≤ k)
    {u lm V c H δ : ℝ} (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hc : 0 < c) (hδ : 0 < δ)
    (hφ0 : ∀ r s, 0 ≤ φ r s) (hφH : ∀ r s, φ r s ≤ H)
    {f₀ : ℝ} (hcap : ∀ r < d, ∀ s < d, φ r s * u * (pi d r + δ) ^ 3 ≤ 1 ∨ φ r s * u * (pi d s + δ) ^ 3 ≤ 1 ∨
      φ r s * u * ((pi d r + δ) ^ 3 + (pi d s + δ) ^ 3 - f₀) ≤ 1 ∨ φ r s * u * f₀ ≤ 1)
    (hf₀ : f₀ * (k : ℝ) ^ 3 ≤ c * a k) (hf₁ : c * a k ≤ f₀ * (k : ℝ) ^ 3)
    (hmono : ∀ i ∈ Finset.Ico 1 k, a i ≤ a k) (hak : c * a k ≤ (k : ℝ) ^ 3)
    (hpt : ∀ i ∈ Finset.Ico 1 k, c * a i ≤ (i : ℝ) ^ 3 ∨ c * a i * (u * H) ≤ (k : ℝ) ^ 3)
    (hV0 : 0 ≤ V) (hV : 2 * lm * c * H ≤ V) :
    w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k))
      - w k * (k : ℝ) ^ 3 * (lm * c * (2 * H + H ^ 2) / (2 * δ ^ 2 * ((d : ℝ) + 2)))
      ≤ ∑ x ∈ (Finset.Ico 1 k).offDiag, hl lm V (a x.1 + a x.2 - a k) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  obtain ⟨hr0, hr1⟩ := row_factor (m + 3) hk4
  set J : ℝ := ((m + 3 : ℕ) : ℝ) with hJ
  set ρ := J ^ 6 * w (m + 3) / ((J - 1) * (J - 2)) with hρ
  set X := J ^ 3 with hX
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; push_cast; linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hJ1
  have hX0 : 0 < X := by linarith
  have hH0 : 0 ≤ H := (hφ0 0 0).trans (hφH 0 0)
  set Pk := lm * c * (2 * H + H ^ 2) / (δ ^ 2 * X) with hPk
  have hPk0 : 0 ≤ Pk := by positivity
  set T := Finset.Ico 1 (m + 3) with hTdef
  have hTc : T.card = m + 2 := by simp [hTdef]
  have hmix := Erdos41D4.pair_mixture T e (fun p => hl lm V (a p.1 + a p.2 - a (m + 3)))
  rw [hTc, show m + 2 - 2 = m by omega] at hmix
  have hc2 : (0 : ℝ) < (m.choose e : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hD := DD_pos hd
  set QQ := fun (S : Finset ℕ) (p : ℕ) => Q (e + 2) (m + 3) S p with hQQ
  have hterm : ∀ S ∈ T.powersetCard (e + 2), ∀ x ∈ S.offDiag,
      ρ * (lm * (2 * (c * th (e + 2) φ (rk S x.1) (rk S x.2) / X)
        + (c * th (e + 2) φ (rk S x.1) (rk S x.2) / X) ^ 2 * (a x.1 + a x.2 - a (m + 3))))
        - ρ * (Pk * (QQ S x.1 + QQ S x.2))
        ≤ hl lm V (a x.1 + a x.2 - a (m + 3)) := by
    intro S hS x hx
    rw [Finset.mem_powersetCard] at hS
    have hx' := Finset.mem_offDiag.mp hx
    have hx1 : x.1 ∈ T := hS.1 hx'.1
    have hx2 : x.2 ∈ T := hS.1 hx'.2.1
    set q := th (e + 2) φ (rk S x.1) (rk S x.2) with hq
    have hq0 : 0 ≤ q := by
      simp only [hq, th]; split_ifs
      · exact hφ0 _ _
      · exact le_rfl
    have hqH : q ≤ H := by
      simp only [hq, th]; split_ifs
      · exact hφH _ _
      · exact hH0
    have hQ1 := Q_nonneg (e + 2) (m + 3) S x.1
    have hQ2 := Q_nonneg (e + 2) (m + 3) S x.2
    have ht := rev_tangent_pen (V := V) (τ := c * q / X) (s := a x.1 + a x.2 - a (m + 3))
      (P := Pk * (QQ S x.1 + QQ S x.2)) hu hlm hlmu (by positivity) hV0 (by positivity)
      (fun hpos => by
        have m1 := hmono _ hx1
        have m2 := hmono _ hx2
        have hcast : ∀ i : ℕ, ((i : ℝ) / J) ^ 3 * X = (i : ℝ) ^ 3 := fun i => by
          rw [hX]; field_simp
        have hpt' : ∀ i ∈ T, c * a i ≤ ((i : ℝ) / J) ^ 3 * X ∨ c * a i * (u * H) ≤ X := by
          intro i hi; rw [hcast]; exact hpt i hi
        by_cases hin : rk S x.1 < e + 2 ∧ rk S x.2 < e + 2 ∧ rk S x.1 ≠ rk S x.2
        · have hqe : q = φ (rk S x.1) (rk S x.2) := by simp only [hq, th]; rw [if_pos hin]
          rw [hqe] at hq0 hqH
          have := cap_or_pen (lm := lm) (x₁ := (x.1 : ℝ) / J) (x₂ := (x.2 : ℝ) / J)
            (Q₁ := QQ S x.1) (Q₂ := QQ S x.2) (π₁ := pi (e + 2) (rk S x.1)) (π₂ := pi (e + 2) (rk S x.2))
            hu hlm hc hδ hX1 (by positivity) (by positivity) hq0 hqH
            (hcap _ hin.1 _ hin.2.1) hpos hak hf₀ hf₁
            (hpt' _ hx1) (hpt' _ hx2) (by simp [hQQ, Q, hJ]) (by simp [hQQ, Q, hJ]) m1 m2
            (by unfold Erdos41RankVar.pi; positivity) (by unfold Erdos41RankVar.pi; positivity)
          rw [← hqe] at this
          exact this
        · left
          have : q = 0 := by simp only [hq, th]; rw [if_neg hin]
          rw [this]; simp)
      (fun _ => by
        have h1 : c * q / X ≤ c * H := by
          calc c * q / X ≤ c * q := div_le_self (by positivity) hX1
            _ ≤ c * H := mul_le_mul_of_nonneg_left hqH hc.le
        nlinarith)
    have hh := hl_nonneg (s := a x.1 + a x.2 - a (m + 3)) hlm hV0
    have e1 : ρ * (lm * (2 * (c * q / X) + (c * q / X) ^ 2 * (a x.1 + a x.2 - a (m + 3))))
        - ρ * (Pk * (QQ S x.1 + QQ S x.2)) = ρ * (lm * (2 * (c * q / X) + (c * q / X) ^ 2 *
          (a x.1 + a x.2 - a (m + 3))) - Pk * (QQ S x.1 + QQ S x.2)) := by ring
    rw [e1]
    calc _ ≤ ρ * hl lm V (a x.1 + a x.2 - a (m + 3)) := mul_le_mul_of_nonneg_left ht hr0
      _ ≤ _ := mul_le_of_le_one_left hh hr1
  set old := fun (S : Finset ℕ) => ρ * lm / X ^ 2 * (2 * X * c * dsum (e + 2) φ
        + c ^ 2 * (∑ p ∈ S, g2 (e + 2) φ (rk S p) * a p) - c ^ 2 * a (m + 3) * Th2 (e + 2) φ)
    with hold
  have hS : ∀ S ∈ T.powersetCard (e + 2),
      old S - ρ * (Pk * ∑ x ∈ S.offDiag, (QQ S x.1 + QQ S x.2))
      ≤ ∑ x ∈ S.offDiag, hl lm V (a x.1 + a x.2 - a (m + 3)) := by
    intro S hSm
    have hcard := (Finset.mem_powersetCard.mp hSm).2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (hterm S hSm))
    rw [Finset.sum_sub_distrib]
    congr 1
    · have e1 : ∀ x ∈ S.offDiag,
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
    · rw [Finset.mul_sum, Finset.mul_sum]
  have hsum := Finset.sum_le_sum hS
  rw [Finset.sum_sub_distrib, hmix] at hsum
  have hpen : ∑ S ∈ T.powersetCard (e + 2), ρ * (Pk * ∑ x ∈ S.offDiag, (QQ S x.1 + QQ S x.2)) ≤
      ρ * Pk * (2 * (((e + 2 : ℕ) : ℝ) - 1)) *
        (((e + 2 : ℕ) : ℝ) * ((m + 3 - 1).choose (e + 2) : ℝ) / (4 * (((e + 2 : ℕ) : ℝ) + 2))) := by
    have e1 : ∀ S ∈ T.powersetCard (e + 2), ρ * (Pk * ∑ x ∈ S.offDiag, (QQ S x.1 + QQ S x.2)) =
        ρ * Pk * (2 * (((e + 2 : ℕ) : ℝ) - 1)) * ∑ p ∈ S, QQ S p := by
      intro S hS
      rw [hQQ]; simp only
      rw [offDiag_Q (e + 2) (m + 3) S (Finset.mem_powersetCard.mp hS).2]; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (var_sum (by omega)) ?_
    have : (0 : ℝ) ≤ 2 * (((e + 2 : ℕ) : ℝ) - 1) := by push_cast; linarith
    positivity
  have hO : ∑ S ∈ T.powersetCard (e + 2), old S = ρ * lm / X ^ 2 *
      (((m + 2).choose (e + 2) : ℝ) * (2 * X * c * dsum (e + 2) φ)
        + c ^ 2 * N a (g2 (e + 2) φ) (m + 3) (e + 2)
        - ((m + 2).choose (e + 2) : ℝ) * (c ^ 2 * a (m + 3) * Th2 (e + 2) φ)) := by
    rw [hold]; simp only
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, ← Finset.mul_sum, Finset.card_powersetCard, hTc, nsmul_eq_mul, nsmul_eq_mul]
    rfl
  rw [hO] at hsum
  have hU : U a (g2 (e + 2) φ) (m + 3) (e + 2) =
      N a (g2 (e + 2) φ) (m + 3) (e + 2) / ((m + 2).choose (e + 2) : ℝ) := by simp [U]
  rw [hU]
  have hrat := choose_ratio e m
  have hJ1' : J - 1 = (m : ℝ) + 2 := by rw [hJ]; push_cast; ring
  have hJ2 : J - 2 = (m : ℝ) + 1 := by rw [hJ]; push_cast; ring
  rw [hJ1', hJ2] at hρ
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hc4e : ((m + 2).choose (e + 2) : ℝ) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose e : ℝ) / DD (e + 2) := by
    rw [eq_div_iff hD.ne']; linarith
  rw [show m + 3 - 1 = m + 2 by omega] at hpen
  rw [hc4e] at hpen hsum
  rw [← mul_le_mul_iff_of_pos_left hc2]
  have hDD : DD (e + 2) = ((e + 2 : ℕ) : ℝ) * (((e + 2 : ℕ) : ℝ) - 1) := rfl
  set NN := N a (g2 (e + 2) φ) (m + 3) (e + 2)
  have key1 : (m.choose e : ℝ) * (w (m + 3) * lm / DD (e + 2) * (2 * c * X * dsum (e + 2) φ
        + c ^ 2 * (NN / (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose e : ℝ) / DD (e + 2))
          - Th2 (e + 2) φ * a (m + 3)))) =
      ρ * lm / X ^ 2 * (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose e : ℝ) / DD (e + 2) *
        (2 * X * c * dsum (e + 2) φ) + c ^ 2 * NN - ((m : ℝ) + 2) * ((m : ℝ) + 1) *
          (m.choose e : ℝ) / DD (e + 2) * (c ^ 2 * a (m + 3) * Th2 (e + 2) φ)) := by
    rw [hρ, hX, show J ^ 6 = (J ^ 3) ^ 2 by ring]
    have := hD.ne'
    have := hc2.ne'
    have : J ^ 3 ≠ 0 := by positivity
    field_simp
    ring
  have key2 : (m.choose e : ℝ) * (w (m + 3) * X * (lm * c * (2 * H + H ^ 2) /
        (2 * δ ^ 2 * (((e + 2 : ℕ) : ℝ) + 2)))) =
      ρ * Pk * (2 * (((e + 2 : ℕ) : ℝ) - 1)) * (((e + 2 : ℕ) : ℝ) *
        (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose e : ℝ) / DD (e + 2)) /
          (4 * (((e + 2 : ℕ) : ℝ) + 2))) := by
    rw [hρ, hPk, hX, hDD]
    have : ((e + 2 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
    have : ((e + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have : J ≠ 0 := hJ0.ne'
    have : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  rw [mul_sub, hc4e, key1, key2]
  linarith


end Erdos41StripRow
