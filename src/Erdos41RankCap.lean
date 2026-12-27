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
import Erdos41RankVar

/-!
# Erdős #41, iteration 10: reverse ledger with the rank-concentration slope cap

The reverse slope at ranks `(r, s)` only needs `φ u (π_r + δ)³ ≤ 1` (or the same with `s`),
where `π_r = (r+1)/(d+1)` is the mean normalized position of rank `r`. The cells where the actual
position exceeds `π_r + δ` are paid by the penalty `Π_k (Q₁ + Q₂)`, and `var_sum` bounds its
average. Its effect is to replace `R₁` by `R₁ - Pn`, `Pn = (2H + H²)/(4 δ² (d+2))`; the marginal
(deficit) coefficient is unchanged. PARTIAL result; it does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41RankCap

open Erdos41ZeroBridge Erdos41Dilation Erdos41Marginal Erdos41General Erdos41Reverse Erdos41RankVar

/-- penalty constant. -/
noncomputable def Pn (d : ℕ) (H δ : ℝ) : ℝ := (2 * H + H ^ 2) / (4 * δ ^ 2 * ((d : ℝ) + 2))

/-- one index: the cap at its own rank either works, or its deviation pays. -/
theorem one_index {u lm c H δ q s ai ak X x π Qo : ℝ} (hu : 0 < u) (hlm : 0 ≤ lm) (hc : 0 < c)
    (hδ : 0 < δ) (hX1 : 1 ≤ X) (hx0 : 0 ≤ x) (hq0 : 0 ≤ q) (hqH : q ≤ H)
    (hcap : q * u * (π + δ) ^ 3 ≤ 1) (hs : 0 < s) (hsai : s ≤ ai) (hsak : s ≤ ak)
    (hak : c * ak ≤ X) (hpt : c * ai ≤ x ^ 3 * X ∨ c * ai * (u * H) ≤ X) (hQo : 0 ≤ Qo) :
    c * q / X * u * s ≤ 1 ∨
      lm * (2 * (c * q / X) + (c * q / X) ^ 2 * s) ≤
        lm * c * (2 * H + H ^ 2) / (δ ^ 2 * X) * ((x - π) ^ 2 + Qo) := by
  have hX0 : 0 < X := by linarith
  have hai : 0 < ai := lt_of_lt_of_le hs hsai
  by_cases hx : x ≤ π + δ
  · left
    have e : c * q / X * u * s = q * u * (c * s) / X := by ring
    rw [e, div_le_one hX0]
    have hcs : c * s ≤ c * ai := mul_le_mul_of_nonneg_left hsai hc.le
    rcases hpt with h | h
    · have h3 : x ^ 3 ≤ (π + δ) ^ 3 := pow_le_pow_left₀ hx0 hx 3
      have hqu : 0 ≤ q * u := mul_nonneg hq0 hu.le
      calc q * u * (c * s) ≤ q * u * (x ^ 3 * X) := mul_le_mul_of_nonneg_left (hcs.trans h) hqu
        _ ≤ q * u * ((π + δ) ^ 3 * X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hX0.le) hqu
        _ = (q * u * (π + δ) ^ 3) * X := by ring
        _ ≤ 1 * X := mul_le_mul_of_nonneg_right hcap hX0.le
        _ = X := one_mul X
    · have hca : 0 ≤ c * ai := by positivity
      calc q * u * (c * s) ≤ q * u * (c * ai) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = q * (u * (c * ai)) := by ring
        _ ≤ H * (u * (c * ai)) := mul_le_mul_of_nonneg_right hqH (by positivity)
        _ = c * ai * (u * H) := by ring
        _ ≤ X := h
  · right
    push Not at hx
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

/-- **Penalized reverse row lemma.** -/
theorem pen_row (a : ℕ → ℝ) {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k) (hk4 : 4 ≤ k)
    {u lm V c H δ : ℝ} (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hc : 0 < c) (hδ : 0 < δ)
    (hφ0 : ∀ r s, 0 ≤ φ r s) (hφH : ∀ r s, φ r s ≤ H)
    (hcap : ∀ r < d, ∀ s < d, φ r s * u * (pi d r + δ) ^ 3 ≤ 1 ∨ φ r s * u * (pi d s + δ) ^ 3 ≤ 1)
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
          rcases hcap _ hin.1 _ hin.2.1 with hc1 | hc1
          · rw [← hqe] at hc1
            have := one_index (lm := lm) (x := (x.1 : ℝ) / J) (Qo := QQ S x.2) hu hlm hc hδ hX1
              (by positivity) hq0 hqH hc1 hpos (by linarith) (by linarith) hak (hpt' _ hx1) hQ2
            simpa [hQQ, Q, hJ] using this
          · rw [← hqe] at hc1
            have := one_index (lm := lm) (x := (x.2 : ℝ) / J) (Qo := QQ S x.1) hu hlm hc hδ hX1
              (by positivity) hq0 hqH hc1 hpos (by linarith) (by linarith) hak (hpt' _ hx2) hQ1
            rcases this with h | h
            · exact Or.inl h
            · right; refine h.trans (le_of_eq ?_); simp only [hQQ, Q, hJ]; ring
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

/-- reverse ledger with the rank cap, before packing (unordered factor `1/2` included). -/
theorem pen_acc {A : Set ℕ} (hA : A.Infinite) {d : ℕ} (hd : 2 ≤ d) {u lm V c H δ : ℝ}
    (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm) (hlmu : lm * (1 + 2 * u) ≤ u ^ 2)
    (hc : 0 < c) (hδ : 0 < δ) (hφ0 : ∀ r s, 0 ≤ φ r s) (hφH : ∀ r s, φ r s ≤ H)
    (hcap : ∀ r < d, ∀ s < d, φ r s * u * (pi d r + δ) ^ 3 ≤ 1 ∨ φ r s * u * (pi d s + δ) ^ 3 ≤ 1)
    (hV0 : 0 ≤ V) (hV : 2 * lm * c * H ≤ V) {L M : ℕ} (hdL : d + 1 ≤ L) (hL4 : 4 ≤ L) (hLM : L ≤ M)
    (hceil : ∀ j ≥ L, c * (rank A j : ℝ) ≤ (j : ℝ) ^ 3)
    (hpt : ∀ k ≥ L, ∀ i ∈ Finset.Ico 1 k,
      c * (rank A i : ℝ) ≤ (i : ℝ) ^ 3 ∨ c * (rank A i : ℝ) * (u * H) ≤ (k : ℝ) ^ 3) :
    ∑ j ∈ Finset.Icc L M, w j * (lm * c * (R1 d φ - Pn d H δ) * (j : ℝ) ^ 3
        + lm * c ^ 2 * R2 d φ / 2 * (rank A j : ℝ))
      ≤ ∑ x ∈ R M, hl lm V ((rv A x : ℤ) : ℝ)
        + lm * c ^ 2 / (2 * DD d) *
          (d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G2 d φ)) := by
  set a : ℕ → ℝ := fun i => (rank A i : ℝ) with ha
  have hD := DD_pos hd
  have ha0 : ∀ p, 0 ≤ a p := fun p => Nat.cast_nonneg _
  have hmono : ∀ p q, 1 ≤ p → p ≤ q → a p ≤ a q := fun p q hp hpq => by
    show (rank A p : ℝ) ≤ rank A q; exact_mod_cast rank_le hA hp hpq
  have hrow : ∀ k ∈ Finset.Icc L M, (w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k))
        - w k * (k : ℝ) ^ 3 * (lm * c * (2 * H + H ^ 2) / (2 * δ ^ 2 * ((d : ℝ) + 2)))) / 2
      ≤ (∑ x ∈ (Finset.Ico 1 k).offDiag, hl lm V (a x.1 + a x.2 - a k)) / 2 := by
    intro k hk
    have hkL := (Finset.mem_Icc.mp hk).1
    refine div_le_div_of_nonneg_right (pen_row a hd (hdL.trans hkL) (hL4.trans hkL) φ hu hlm hlmu
      hc hδ hφ0 hφH hcap (fun i hi => hmono i k (Finset.mem_Ico.mp hi).1
        (Finset.mem_Ico.mp hi).2.le) (hceil k hkL) (hpt k hkL) hV0 hV) (by norm_num)
  have hup : ∑ k ∈ Finset.Icc L M, (w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k))
        - w k * (k : ℝ) ^ 3 * (lm * c * (2 * H + H ^ 2) / (2 * δ ^ 2 * ((d : ℝ) + 2)))) / 2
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
  have hsplit : ∑ k ∈ Finset.Icc L M, (w k * lm / DD d * (2 * c * (k : ℝ) ^ 3 * dsum d φ
        + c ^ 2 * (U a (g2 d φ) k d - Th2 d φ * a k))
        - w k * (k : ℝ) ^ 3 * (lm * c * (2 * H + H ^ 2) / (2 * δ ^ 2 * ((d : ℝ) + 2)))) / 2 =
      ∑ j ∈ Finset.Icc L M, w j * (lm * c * (R1 d φ - Pn d H δ) * (j : ℝ) ^ 3
          + lm * c ^ 2 * R2 d φ / 2 * a j)
        + lm * c ^ 2 / (2 * DD d) * (∑ j ∈ Finset.Icc L M, w j * U a (g2 d φ) j d
            - cg (g2 d φ) d * ∑ j ∈ Finset.Icc L M, w j * a j) := by
    have hk : R2 d φ = (cg (g2 d φ) d - Th2 d φ) / DD d := by
      rw [cg2]; field_simp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hδ2 : δ ^ 2 ≠ 0 := by positivity
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    rw [hk, R1, Pn]; field_simp; ring
  rw [hsplit] at hup
  have hco : 0 ≤ lm * c ^ 2 / (2 * DD d) := by positivity
  have hm2 := mul_le_mul_of_nonneg_left hmarg hco
  rw [mul_neg] at hm2
  linarith

set_option maxHeartbeats 1000000 in
/-- **Combined ceiling theorem with the rank cap.** -/
theorem pen_ceiling_ge {A : Set ℕ} (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) {u lm H δ : ℝ} (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hδ : 0 < δ) (hφ0 : ∀ r s, 0 ≤ φ r s)
    (hφH : ∀ r s, φ r s ≤ H)
    (hcap : ∀ r < d, ∀ s < d, φ r s * u * (pi d r + δ) ^ 3 ≤ 1 ∨ φ r s * u * (pi d s + δ) ^ 3 ≤ 1)
    (hmc : lm * R2 d φ / 2 ≤ B d)
    {C : ℝ} (hC : 0 < C) {j₀ : ℕ} (hceil : ∀ j ≥ j₀, (rank A j : ℝ) < C * (j : ℝ) ^ 3) :
    B d + lm * (R1 d φ - Pn d H δ + R2 d φ / 2) ≤ 3 * (1 + lm) * C := by
  by_contra hlt
  push Not at hlt
  set E := B d + lm * (R1 d φ - Pn d H δ + R2 d φ / 2) with hE
  have hE0 : 0 < E := lt_trans (by positivity) hlt
  have hD := DD_pos hd
  have hH0 : 0 ≤ H := (hφ0 0 0).trans (hφH 0 0)
  set c := C⁻¹ with hcd
  have hc0 : 0 < c := inv_pos.mpr hC
  have hcC : c * C = 1 := inv_mul_cancel₀ hC.ne'
  set V := 2 * lm * c * H with hVd
  have hV0 : 0 ≤ V := by positivity
  set L := j₀ + d + 4 + ⌈c * (rank A j₀ : ℝ) * (u * H)⌉₊ with hLdef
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
  have hf := Erdos41Reverse.fwd_acc hA hd c (L := L) (M := M) (by omega) (by omega) hM2
  have hr := pen_acc hA hd φ hu hlm hlmu hc0 hδ hφ0 hφH hcap hV0 le_rfl (L := L) (M := M)
    (by omega) (by omega) hM2 hceil' hpt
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
    have h3 : (M : ℝ) * w M * (C * (M : ℝ) ^ 3) = C * ((M : ℝ) * w M * (M : ℝ) ^ 3) := by ring
    have h4 := mul_le_mul_of_nonneg_left h1 hC.le
    linarith
  have hEf : d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G d c) / DD d
      ≤ Kf := by
    rw [hKf, ← hK1]; gcongr
  have hEr : lm * c ^ 2 / (2 * DD d) *
      (d * (((M : ℝ) * w M * rank A M + ((L : ℝ) + 3) * w L * rank A L) * G2 d φ)) ≤ Kr := by
    rw [hKr, ← hK1]; gcongr
  have hmain : c * E * (hsum M - L - 12) ≤
      ∑ j ∈ Finset.Icc L M, w j * (2 * (c * B d) * (j : ℝ) ^ 3 - c ^ 2 * B d * (rank A j : ℝ))
      + ∑ j ∈ Finset.Icc L M, w j * (lm * c * (R1 d φ - Pn d H δ) * (j : ℝ) ^ 3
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

/-- **End-to-end bound with the rank cap.** -/
theorem liminf_le_pen (A : Set ℕ) (h3 : NtupleCondition A 3) (hA : A.Infinite) {d : ℕ}
    (hd : 2 ≤ d) {u lm H δ b : ℝ} (φ : ℕ → ℕ → ℝ) (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hδ : 0 < δ) (hφ0 : ∀ r s, 0 ≤ φ r s)
    (hφH : ∀ r s, φ r s ≤ H)
    (hcap : ∀ r < d, ∀ s < d, φ r s * u * (pi d r + δ) ^ 3 ≤ 1 ∨ φ r s * u * (pi d s + δ) ^ 3 ≤ 1)
    (hmc : lm * R2 d φ / 2 ≤ B d) (hb : 0 < b)
    (hE : b * (1 + lm) ≤ B d + lm * (R1 d φ - Pn d H δ + R2 d φ / 2)) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) ≤
      (3 / b : ℝ) ^ (1/3 : ℝ) :=
  liminf_le_of_ceiling hA hb fun C hC _ hceil => by
    have h := hE.trans (pen_ceiling_ge h3 hA hd φ hu hlm hlmu hδ hφ0 hφH hcap hmc hC hceil)
    have h1 : 0 < 1 + lm := by linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon h1]

end Erdos41RankCap
