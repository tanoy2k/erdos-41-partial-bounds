import Erdos41RankCap

/-!
# Erdős Problem #41: base lemmas for the strip ledger

* `M3` : exact third rising moment of an order statistic,
  `Σ_S Σ_p g(rk p) p(p+1)(p+2) = Σ_r g r (r+1)(r+2)(r+3) C(j+2, d+3)`.
* `U_add`, `U_sub`, `U_mono`, `U_nonneg`, `U_le_of_le` : linearity / monotonicity of `U` in `g` and `a`.
* `U_cube_le` : if `0 ≤ h` and `a p ≤ C p(p+1)(p+2) + K₀` on `[1, j)`, then
  `U a h j d ≤ C · cg h d · P3 j + K₀ · Σ_{r<d} h r`.
This is a PARTIAL result; it does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41StripBase

open Erdos41ZeroBridge Erdos41Dilation Erdos41Marginal Erdos41General Erdos41Reverse Erdos41RankVar

theorem M3 (g : ℕ → ℝ) : ∀ j, 1 ≤ j → ∀ d,
    N (fun p => (p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) g j d =
      ∑ r ∈ Finset.range d,
        g r * (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((j + 2).choose (d + 3) : ℝ)) := by
  refine N_closed _ g
    (fun r j d => ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((j + 2).choose (d + 3) : ℝ))
    ?_ ?_ ?_
  · intro d r hr; show _ * ((1 + 2 : ℕ).choose (d + 3) : ℝ) = 0
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro j hj e r _
    beta_reduce
    rw [show (j + 1 + 2).choose (e + 1 + 3) = (j + 2).choose (e + 3) + (j + 2).choose (e + 4) by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, show e + 1 + 3 = (e + 3) + 1 by ring,
        Nat.choose_succ_succ]]
    push_cast; ring
  · intro j hj e
    beta_reduce
    rw [show (j + 1 + 2).choose (e + 1 + 3) = (j + 2).choose (e + 3) + (j + 2).choose (e + 4) by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, show e + 1 + 3 = (e + 3) + 1 by ring,
        Nat.choose_succ_succ]]
    push_cast
    -- (e+3) C(j+2,e+3) = (j+2) C(j+1,e+2);  (e+2) C(j+1,e+2) = (j+1) C(j,e+1); (e+1) C(j,e+1) = j C(j-1,e)
    have h1 := ch1 j e hj
    have h2 := ch2 j e
    have h3 : ((e : ℝ) + 3) * ((j + 2).choose (e + 3) : ℝ) = ((j : ℝ) + 2) * ((j + 1).choose (e + 2) : ℝ) := by
      have := ch2 (j + 1) (e + 1)
      push_cast at this
      rw [show e + 1 + 2 = e + 3 by ring, show j + 1 + 1 = j + 2 by ring] at this
      linear_combination this
    linear_combination (((e : ℝ) + 1) * ((e : ℝ) + 2)) * h3 + ((e : ℝ) + 1) * ((j : ℝ) + 2) * h2
      + ((j : ℝ) + 2) * ((j : ℝ) + 1) * h1

theorem N_add (a g h : ℕ → ℝ) (j d : ℕ) : N a (fun r => g r + h r) j d = N a g j d + N a h j d := by
  simp only [N, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring

theorem U_add (a g h : ℕ → ℝ) (j d : ℕ) : U a (fun r => g r + h r) j d = U a g j d + U a h j d := by
  simp only [U, N_add]; ring

/-- `U` is monotone in the rank weight (only ranks `< d` matter) for nonnegative `a` on `[1,j)`. -/
theorem N_mono (a g h : ℕ → ℝ) (j d : ℕ) (ha : ∀ p, 1 ≤ p → p < j → 0 ≤ a p)
    (hgh : ∀ r < d, g r ≤ h r) : N a g j d ≤ N a h j d := by
  unfold N
  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_powersetCard] at hS
  have hpT := hS.1 hp
  rw [Finset.mem_Ico] at hpT
  have hr : rk S p < d := by rw [← hS.2]; exact Erdos41D4.rk_lt hp
  exact mul_le_mul_of_nonneg_right (hgh _ hr) (ha p hpT.1 hpT.2)

theorem U_mono (a g h : ℕ → ℝ) (j d : ℕ) (ha : ∀ p, 1 ≤ p → p < j → 0 ≤ a p)
    (hgh : ∀ r < d, g r ≤ h r) : U a g j d ≤ U a h j d :=
  div_le_div_of_nonneg_right (N_mono a g h j d ha hgh) (Nat.cast_nonneg _)

/-- `U` is monotone in `a` for nonnegative rank weights. -/
theorem N_le_of_le (a b h : ℕ → ℝ) (j d : ℕ) (hab : ∀ p, 1 ≤ p → p < j → a p ≤ b p)
    (hh : ∀ r < d, 0 ≤ h r) : N a h j d ≤ N b h j d := by
  unfold N
  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_powersetCard] at hS
  have hpT := hS.1 hp
  rw [Finset.mem_Ico] at hpT
  have hr : rk S p < d := by rw [← hS.2]; exact Erdos41D4.rk_lt hp
  exact mul_le_mul_of_nonneg_left (hab p hpT.1 hpT.2) (hh _ hr)

theorem N_const (h : ℕ → ℝ) (K : ℝ) : ∀ j, 1 ≤ j → ∀ d,
    N (fun _ => K) h j d = K * ∑ r ∈ Finset.range d, h r * ((j - 1).choose d : ℝ) := by
  intro j hj d
  have := M0 h j hj d
  have e : N (fun _ => K) h j d = K * N (fun _ => (1 : ℝ)) h j d := by
    simp only [N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring
  rw [e, this]

/-- the cube bound for the order-statistic mean. -/
theorem U_cube_le (a h : ℕ → ℝ) {j d : ℕ} (hj : d + 1 ≤ j) {C K₀ : ℝ}
    (hh : ∀ r < d, 0 ≤ h r)
    (hab : ∀ p, 1 ≤ p → p < j → a p ≤ C * ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) + K₀) :
    U a h j d ≤ C * cg h d * P3 j + K₀ * ∑ r ∈ Finset.range d, h r := by
  have hj1 : 1 ≤ j := by omega
  have h1 := N_le_of_le a (fun p => C * ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) + K₀) h j d hab hh
  have e1 : N (fun p => C * ((p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) + K₀) h j d =
      C * N (fun p => (p : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 2)) h j d + N (fun _ => K₀) h j d := by
    simp only [N, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring
  rw [e1, M3 h j hj1 d, N_const h K₀ j hj1 d] at h1
  have hc0 : (0 : ℝ) < ((j - 1).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  -- C(j+2,d+3) (r+1)(r+2)(r+3) = al d r * P3 j * C(j-1,d)
  have hkey : ∀ r : ℕ, ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((j + 2).choose (d + 3) : ℝ)
      = al d r * P3 j * ((j - 1).choose d : ℝ) := by
    intro r
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have n1 := Erdos41D4.smc m d
    have n2 := Erdos41D4.smc (m + 1) (d + 1)
    have n3 := Erdos41D4.smc (m + 2) (d + 2)
    have hc : ((m + 3).choose (d + 3) : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3)) =
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) * (m.choose d : ℝ) := by
      have r1 : ((m : ℝ) + 1) * (m.choose d : ℝ) = ((m + 1).choose (d + 1) : ℝ) * ((d : ℝ) + 1) := by
        exact_mod_cast n1
      have r2 : ((m : ℝ) + 2) * ((m + 1).choose (d + 1) : ℝ) =
          ((m + 2).choose (d + 2) : ℝ) * ((d : ℝ) + 2) := by exact_mod_cast n2
      have r3 : ((m : ℝ) + 3) * ((m + 2).choose (d + 2) : ℝ) =
          ((m + 3).choose (d + 3) : ℝ) * ((d : ℝ) + 3) := by exact_mod_cast n3
      linear_combination (-(((d : ℝ) + 1) * ((d : ℝ) + 2))) * r3
        - ((m : ℝ) + 3) * ((d : ℝ) + 1) * r2 - ((m : ℝ) + 3) * ((m : ℝ) + 2) * r1
    rw [show m + 1 + 2 = m + 3 by ring]
    have hP : ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) ≠ 0 := by positivity
    unfold al P3
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination (((r : ℝ) + 1) * ((r : ℝ) + 1 + 1) * ((r : ℝ) + 1 + 2)) * hc
  have hcg : cg h d = ∑ r ∈ Finset.range d, h r * al d r := by
    have := cg_closed h d
    rw [← eq_div_iff (P3_pos d).ne'] at this
    rw [this, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by unfold al; ring
  unfold U
  rw [div_le_iff₀ hc0]
  refine h1.trans (le_of_eq ?_)
  rw [hcg]
  simp only [hkey, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

end Erdos41StripBase
