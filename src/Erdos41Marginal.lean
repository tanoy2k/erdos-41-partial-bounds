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
import Erdos41Dilation

/-!
# Erdős #41, iteration 7: discrete common marginals for order statistics (Mathlib only)

`N a g j d = Σ_{S ⊆ [1,j-1], |S| = d} Σ_{p ∈ S} g(rank_S p) a_p` (rank is 0-based).
* `N_succ`  (division-free, adjoining the pivot `j`):
  `N (j+1) (e+1) = N j (e+1) + N j e + C(j-1,e) g(e) a_j`.
* `U_step`  (normalized, `U = N / C(j-1,d)`):
  `j (U (j+1) (e+1) - U j (e+1)) = (e+1) (U j e + g e a_j - U j (e+1))`.
* `level_identity` : the exact telescoped level identity using `Erdos41Dilation.telescope`.
-/

namespace Erdos41Marginal

/-- 0-based rank of `p` in `S`. -/
def rk (S : Finset ℕ) (p : ℕ) : ℕ := (S.filter (· < p)).card

/-- rank-weighted order-statistic sum over `d`-subsets of `[1, j-1]`. -/
noncomputable def N (a g : ℕ → ℝ) (j d : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Ico 1 j).powersetCard d, ∑ p ∈ S, g (rk S p) * a p

/-- normalized order-statistic mean. -/
noncomputable def U (a g : ℕ → ℝ) (j d : ℕ) : ℝ := N a g j d / ((j - 1).choose d : ℝ)

theorem Ico_succ_insert (j : ℕ) (hj : 1 ≤ j) : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

theorem rk_insert_top {T : Finset ℕ} {j : ℕ} (hT : ∀ p ∈ T, p < j) :
    rk (insert j T) j = T.card := by
  unfold rk
  rw [Finset.filter_insert, if_neg (lt_irrefl j)]
  congr 1
  exact Finset.filter_true_of_mem hT

theorem rk_insert_low {T : Finset ℕ} {j p : ℕ} (hp : p < j) :
    rk (insert j T) p = rk T p := by
  unfold rk
  rw [Finset.filter_insert, if_neg (by omega)]

/-- Division-free order-statistic recursion by adjoining the pivot `j`. -/
theorem N_succ (a g : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) (e : ℕ) :
    N a g (j + 1) (e + 1) = N a g j (e + 1) + N a g j e + ((j - 1).choose e : ℝ) * g e * a j := by
  unfold N
  have hjn : j ∉ Finset.Ico 1 j := by simp
  rw [Ico_succ_insert j hj, Finset.powersetCard_succ_insert hjn]
  rw [Finset.sum_union]
  · rw [Finset.sum_image]
    · have hrow : ∀ T ∈ (Finset.Ico 1 j).powersetCard e,
          ∑ p ∈ insert j T, g (rk (insert j T) p) * a p =
            ∑ p ∈ T, g (rk T p) * a p + g e * a j := by
        intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hlt : ∀ p ∈ T, p < j := fun p hp => (Finset.mem_Ico.mp (hT.1 hp)).2
        have hjT : j ∉ T := fun h => lt_irrefl j (hlt j h)
        rw [Finset.sum_insert hjT, rk_insert_top hlt, hT.2, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun p hp => by rw [rk_insert_low (hlt p hp)]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_powersetCard, Nat.card_Ico, nsmul_eq_mul]
      ring
    · intro T₁ h₁ T₂ h₂ h
      have hj1 : j ∉ T₁ := fun hh => hjn ((Finset.mem_powersetCard.mp h₁).1 hh)
      have hj2 : j ∉ T₂ := fun hh => hjn ((Finset.mem_powersetCard.mp h₂).1 hh)
      rw [← Finset.erase_insert hj1, ← Finset.erase_insert hj2]
      exact congrArg (fun S => Finset.erase S j) h
  · rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS'
    exact hjn ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self j T))

/-- Normalized recursion: `j ΔU_{e+1} = (e+1)(U_e + g(e) a_j - U_{e+1})` whenever `e + 2 ≤ j`. -/
theorem U_step (a g : ℕ → ℝ) {j e : ℕ} (hj : e + 2 ≤ j) :
    (j : ℝ) * (U a g (j + 1) (e + 1) - U a g j (e + 1)) =
      ((e : ℝ) + 1) * (U a g j e + g e * a j - U a g j (e + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  unfold U
  rw [N_succ a g (by omega) e]
  simp only [Nat.add_sub_cancel]
  have hpas : ((m + 1).choose (e + 1) : ℝ) = (m.choose e : ℝ) + (m.choose (e + 1) : ℝ) := by
    rw [Nat.choose_succ_succ']; push_cast; ring
  have hrat : (m.choose (e + 1) : ℝ) * ((e : ℝ) + 1) = (m.choose e : ℝ) * ((m : ℝ) - e) := by
    have := Nat.choose_succ_right_eq m e
    have h' : ((m - e : ℕ) : ℝ) = (m : ℝ) - e := by rw [Nat.cast_sub (by omega)]
    rw [← h']; exact_mod_cast this
  have hc1 : (0 : ℝ) < (m.choose (e + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hme : (0 : ℝ) < (m : ℝ) - e := by
    have : (e : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : e + 1 ≤ m)
    linarith
  have hc0 : (m.choose e : ℝ) = (m.choose (e + 1) : ℝ) * ((e : ℝ) + 1) / ((m : ℝ) - e) := by
    rw [eq_div_iff hme.ne']; linarith
  rw [hpas, hc0]
  push_cast
  field_simp
  ring

/-- Exact telescoped level identity (any `L ≥ e+2`, `L ≤ M`), with explicit endpoint terms. -/
theorem level_identity (a g : ℕ → ℝ) (e : ℕ) {L M : ℕ} (hL : e + 2 ≤ L) (hLM : L ≤ M) :
    ((e : ℝ) + 4) * ∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * U a g j (e + 1) =
      ((e : ℝ) + 1) * ∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * (U a g j e + g e * a j)
        - ((M : ℝ) * Erdos41Dilation.w M * U a g (M + 1) (e + 1)
          - ((L : ℝ) + 3) * Erdos41Dilation.w L * U a g L (e + 1)) := by
  have ht := Erdos41Dilation.telescope (fun j => U a g j (e + 1)) (by omega : 1 ≤ L) M hLM
  have hs : ∀ j ∈ Finset.Icc L M, Erdos41Dilation.w j *
      ((j : ℝ) * (U a g (j + 1) (e + 1) - U a g j (e + 1)) - 3 * U a g j (e + 1)) =
      ((e : ℝ) + 1) * (Erdos41Dilation.w j * (U a g j e + g e * a j))
        - ((e : ℝ) + 4) * (Erdos41Dilation.w j * U a g j (e + 1)) := by
    intro j hj
    rw [U_step a g (by have := (Finset.mem_Icc.mp hj).1; omega)]; ring
  rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  linarith

theorem N_zero (a g : ℕ → ℝ) (j : ℕ) : N a g j 0 = 0 := by
  simp [N, Finset.powersetCard_zero]

theorem U_zero (a g : ℕ → ℝ) (j : ℕ) : U a g j 0 = 0 := by
  simp [U, N_zero]

/-- Uniform bound `|N| ≤ C(j-1,d)·d·G·A`. -/
theorem N_abs_le (a g : ℕ → ℝ) {j d : ℕ} {G A : ℝ} (hG : ∀ r, |g r| ≤ G)
    (hA : ∀ p, 1 ≤ p → p < j → |a p| ≤ A) :
    |N a g j d| ≤ ((j - 1).choose d : ℝ) * (d * (G * A)) := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  unfold N
  calc _ ≤ ∑ S ∈ (Finset.Ico 1 j).powersetCard d, |∑ p ∈ S, g (rk S p) * a p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.Ico 1 j).powersetCard d, (d * (G * A) : ℝ) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [Finset.mem_powersetCard] at hS
        calc _ ≤ ∑ p ∈ S, |g (rk S p) * a p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ S, G * A := Finset.sum_le_sum fun p hp => by
              have hm := Finset.mem_Ico.mp (hS.1 hp)
              rw [abs_mul]
              exact mul_le_mul (hG _) (hA p hm.1 hm.2) (abs_nonneg _) hG0
          _ = _ := by rw [Finset.sum_const, hS.2, nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, Nat.card_Ico, nsmul_eq_mul]

theorem U_abs_le (a g : ℕ → ℝ) {j d : ℕ} {G A : ℝ} (hdj : d + 1 ≤ j) (hG : ∀ r, |g r| ≤ G)
    (hA : ∀ p, 1 ≤ p → p < j → |a p| ≤ A) : |U a g j d| ≤ d * (G * A) := by
  have hc : (0 : ℝ) < ((j - 1).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold U
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  have := N_abs_le a g (d := d) hG hA
  linarith

/-- marginal coefficient: `c(0)=0`, `c(e+1) = (e+1)/(e+4) (c(e) + g(e))`
(closed form `Σ_{r<d} g(r) P(r+1)/P(d+1)`, checked exactly in `p41_i7_pair_bridge.py`). -/
noncomputable def cg (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | e + 1 => ((e : ℝ) + 1) / ((e : ℝ) + 4) * (cg g e + g e)

/-- **Discrete common-marginal theorem with explicit endpoint error.**
For `d + 1 ≤ L ≤ M`, `|g| ≤ G`, `|a_p| ≤ A` on `[1, M]`:
`|Σ_{L..M} w_j U(j,d) - c_g(d) Σ_{L..M} w_j a_j| ≤ d (M w_M + (L+3) w_L) G A`. -/
theorem common_marginal (a g : ℕ → ℝ) {G A : ℝ} {L M : ℕ} (hG : ∀ r, |g r| ≤ G)
    (hA : ∀ p, 1 ≤ p → p ≤ M → |a p| ≤ A) (hL1 : 1 ≤ L) (hLM : L ≤ M) :
    ∀ d : ℕ, d + 1 ≤ L →
      |∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * U a g j d
        - cg g d * ∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * a j| ≤
      d * (((M : ℝ) * Erdos41Dilation.w M + ((L : ℝ) + 3) * Erdos41Dilation.w L) * (G * A)) := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 1 le_rfl (by omega))
  have hwM : 0 ≤ (M : ℝ) * Erdos41Dilation.w M := mul_nonneg (Nat.cast_nonneg _)
    (Erdos41Dilation.w_pos M (by omega)).le
  have hwL : 0 ≤ ((L : ℝ) + 3) * Erdos41Dilation.w L := mul_nonneg (by positivity)
    (Erdos41Dilation.w_pos L hL1).le
  set c := ((M : ℝ) * Erdos41Dilation.w M + ((L : ℝ) + 3) * Erdos41Dilation.w L) * (G * A) with hc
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
      (fun p h1 h2 => hA p h1 (by omega))
    set X := ∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * U a g j (e + 1)
    set Y := ∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * U a g j e
    set Z := ∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * a j
    have hsplit : ∑ j ∈ Finset.Icc L M, Erdos41Dilation.w j * (U a g j e + g e * a j) = Y + g e * Z := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit] at hlev
    set Bd := (M : ℝ) * Erdos41Dilation.w M * U a g (M + 1) (e + 1)
      - ((L : ℝ) + 3) * Erdos41Dilation.w L * U a g L (e + 1)
    have hBd : |Bd| ≤ ((e : ℝ) + 1) * c := by
      have h1 : |(M : ℝ) * Erdos41Dilation.w M * U a g (M + 1) (e + 1)| ≤
          (M : ℝ) * Erdos41Dilation.w M * (((e + 1 : ℕ) : ℝ) * (G * A)) := by
        rw [abs_mul, abs_of_nonneg hwM]; exact mul_le_mul_of_nonneg_left hB1 hwM
      have h2 : |((L : ℝ) + 3) * Erdos41Dilation.w L * U a g L (e + 1)| ≤
          ((L : ℝ) + 3) * Erdos41Dilation.w L * (((e + 1 : ℕ) : ℝ) * (G * A)) := by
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
    have hY := ih'
    have hab : |((e : ℝ) + 1) * (Y - cg g e * Z) - Bd| ≤ ((e : ℝ) + 1) * (e * c) + ((e : ℝ) + 1) * c := by
      calc _ ≤ |((e : ℝ) + 1) * (Y - cg g e * Z)| + |Bd| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 1)]
          exact add_le_add (mul_le_mul_of_nonneg_left hY (by positivity)) hBd
    push_cast
    nlinarith

end Erdos41Marginal
