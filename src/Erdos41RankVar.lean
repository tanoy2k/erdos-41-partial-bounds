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
import Erdos41Reverse

/-!
# Erdős #41, iteration 10: rank concentration for the reverse slope cap

Uniform `d`-subsets `S` of `[1, j)`. `rk S p` is the number of elements of `S` below `p`, so rank
`r` (0-indexed) has mean position `π_r = (r+1)/(d+1)` after division by `j`.
* `N_closed`: moments by `N_succ` induction:
  `Σ_S 1 = C(j-1,d)`, `Σ_S i_r = (r+1) C(j,d+1)`, `Σ_S i_r (i_r+1) = (r+1)(r+2) C(j+1,d+2)`.
* `var_rank`: `Σ_S (i_r/j - π_r)² ≤ C(j-1,d) / (4 (d+2))`.
* `var_sum`: summed over all ranks, `≤ d C(j-1,d) / (4(d+2))`.
* `rev_tangent_pen`: tangent with a penalty `P ≥ 0` that absorbs the cap failures.
-/

namespace Erdos41RankVar

open Erdos41Marginal Erdos41Reverse

/-- generic closed form for `N` from the pivot recursion. -/
theorem N_closed (a g : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀ d r, r < d → F r 1 d = 0)
    (hs : ∀ j, 1 ≤ j → ∀ e r, r < e → F r (j + 1) (e + 1) = F r j (e + 1) + F r j e)
    (ht : ∀ j, 1 ≤ j → ∀ e, F e (j + 1) (e + 1) = F e j (e + 1) + ((j - 1).choose e : ℝ) * a j) :
    ∀ j, 1 ≤ j → ∀ d, N a g j d = ∑ r ∈ Finset.range d, g r * F r j d := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro d
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp [N]
    · have : (Finset.Ico 1 1).powersetCard d = ∅ := by simp; omega
      rw [N, this, Finset.sum_empty]
      symm; exact Finset.sum_eq_zero fun r hr => by rw [hb d r (Finset.mem_range.mp hr), mul_zero]
  | succ j hj ih =>
    intro d
    rcases d with _ | e
    · simp [N]
    · rw [N_succ a g hj e, ih, ih, Finset.sum_range_succ, Finset.sum_range_succ (n := e)]
      rw [ht j hj e]
      have : ∑ r ∈ Finset.range e, g r * F r (j + 1) (e + 1) =
          ∑ r ∈ Finset.range e, g r * F r j (e + 1) + ∑ r ∈ Finset.range e, g r * F r j e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r hr => by rw [hs j hj e r (Finset.mem_range.mp hr)]; ring
      rw [this]; ring

theorem ch1 (j e : ℕ) (hj : 1 ≤ j) :
    ((e : ℝ) + 1) * (j.choose (e + 1) : ℝ) = j * ((j - 1).choose e : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h' : ((m + 1 : ℕ) : ℝ) * (m.choose e : ℝ) = ((m + 1).choose (e + 1) : ℝ) * ((e + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m e
  push_cast at h' ⊢; linarith

theorem ch2 (j e : ℕ) :
    ((e : ℝ) + 2) * ((j + 1).choose (e + 2) : ℝ) = (j + 1) * (j.choose (e + 1) : ℝ) := by
  have h' : ((j + 1 : ℕ) : ℝ) * (j.choose (e + 1) : ℝ) =
      ((j + 1).choose (e + 2) : ℝ) * ((e + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq j (e + 1)
  push_cast at h'; linarith

theorem pascal (j k : ℕ) (hj : 1 ≤ j) :
    (j.choose (k + 1) : ℝ) = ((j - 1).choose (k + 1) : ℝ) + ((j - 1).choose k : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_succ_succ]; push_cast; ring

theorem M0 (g : ℕ → ℝ) : ∀ j, 1 ≤ j → ∀ d,
    N (fun _ => 1) g j d = ∑ r ∈ Finset.range d, g r * ((j - 1).choose d : ℝ) := by
  refine N_closed _ g (fun _ j d => ((j - 1).choose d : ℝ)) ?_ ?_ ?_
  · intro d r hr; show ((1 - 1).choose d : ℝ) = 0
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro j hj e r _; simp only [Nat.add_sub_cancel]; exact pascal j e hj
  · intro j hj e; simp only [Nat.add_sub_cancel, mul_one]; exact pascal j e hj

theorem M1 (g : ℕ → ℝ) : ∀ j, 1 ≤ j → ∀ d,
    N (fun p => (p : ℝ)) g j d = ∑ r ∈ Finset.range d, g r * (((r : ℝ) + 1) * (j.choose (d + 1) : ℝ)) := by
  refine N_closed _ g (fun r j d => ((r : ℝ) + 1) * (j.choose (d + 1) : ℝ)) ?_ ?_ ?_
  · intro d r hr; show _ * ((1 : ℕ).choose (d + 1) : ℝ) = 0
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro j hj e r _
    beta_reduce
    rw [show (j + 1).choose (e + 1 + 1) = j.choose (e + 1) + j.choose (e + 2) by
      rw [Nat.choose_succ_succ]]
    push_cast; ring
  · intro j hj e
    beta_reduce
    rw [show (j + 1).choose (e + 1 + 1) = j.choose (e + 1) + j.choose (e + 2) by
      rw [Nat.choose_succ_succ]]
    push_cast
    have := ch1 j e hj
    linear_combination this

theorem M2 (g : ℕ → ℝ) : ∀ j, 1 ≤ j → ∀ d,
    N (fun p => (p : ℝ) * ((p : ℝ) + 1)) g j d =
      ∑ r ∈ Finset.range d, g r * (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((j + 1).choose (d + 2) : ℝ)) := by
  refine N_closed _ g (fun r j d => ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((j + 1).choose (d + 2) : ℝ))
    ?_ ?_ ?_
  · intro d r hr; show _ * ((1 + 1 : ℕ).choose (d + 2) : ℝ) = 0
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro j hj e r _
    beta_reduce
    rw [show (j + 1 + 1).choose (e + 1 + 2) = (j + 1).choose (e + 2) + (j + 1).choose (e + 3) by
      rw [Nat.choose_succ_succ]]
    push_cast; ring
  · intro j hj e
    beta_reduce
    rw [show (j + 1 + 1).choose (e + 1 + 2) = (j + 1).choose (e + 2) + (j + 1).choose (e + 3) by
      rw [Nat.choose_succ_succ]]
    push_cast
    have h1 := ch1 j e hj
    have h2 := ch2 j e
    linear_combination ((e : ℝ) + 1) * h2 + ((j : ℝ) + 1) * h1

theorem N_lin3 (a1 a2 a3 g : ℕ → ℝ) (α β γ : ℝ) (j d : ℕ) :
    N (fun p => α * a1 p + β * a2 p + γ * a3 p) g j d =
      α * N a1 g j d + β * N a2 g j d + γ * N a3 g j d := by
  simp only [N, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring

/-- mean position of rank `r` among `d`. -/
noncomputable def pi (d r : ℕ) : ℝ := ((r : ℝ) + 1) / ((d : ℝ) + 1)

theorem E_le {q D k : ℝ} (hq : 0 ≤ q) (hqD : q ≤ D) (hD : 0 < D) (hk : 0 < k) :
    q * (q + 1) * (k + 1) / (D * (D + 1) * k) - q / (D * k) - q ^ 2 / D ^ 2 ≤ 1 / (4 * (D + 1)) := by
  have e : q * (q + 1) * (k + 1) / (D * (D + 1) * k) - q / (D * k) - q ^ 2 / D ^ 2 =
      q * (D - q) * (k - D) / (D ^ 2 * (D + 1) * k) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ q * (D - q) := mul_nonneg hq (by linarith)
  have h2 : 4 * (q * (D - q)) ≤ D ^ 2 := by nlinarith [sq_nonneg (D - 2 * q)]
  nlinarith [mul_nonneg h1 hD.le, mul_le_mul_of_nonneg_right h2 hk.le, mul_nonneg h1 hk.le]

/-- **Variance of one order statistic.** -/
theorem var_rank {j d r : ℕ} (hj : 1 ≤ j) (hr : r < d) :
    N (fun p => ((p : ℝ) / j - pi d r) ^ 2) (fun s => if s = r then 1 else 0) j d ≤
      ((j - 1).choose d : ℝ) / (4 * ((d : ℝ) + 2)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  set π := pi d r with hπ
  have e : (fun p : ℕ => ((p : ℝ) / j - π) ^ 2) = fun p : ℕ =>
      (1 / (j : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) + 1)) + (-1 / (j : ℝ) ^ 2 - 2 * π / j) * (p : ℝ)
        + π ^ 2 * 1 := by
    funext p; field_simp; ring
  rw [e, N_lin3, M0 _ j hj, M1 _ j hj, M2 _ j hj]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hr, ite_true]
  set C0 := ((j - 1).choose d : ℝ)
  have hC0 : 0 ≤ C0 := Nat.cast_nonneg _
  have h1 := ch1 j d hj
  have h2 := ch2 j d
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hC1 : (j.choose (d + 1) : ℝ) = j * C0 / ((d : ℝ) + 1) := by
    rw [eq_div_iff hd.ne']; linarith
  have hC2 : ((j + 1).choose (d + 2) : ℝ) = (j + 1) * j * C0 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
    rw [eq_div_iff (by positivity)]; rw [hC1] at h2; field_simp at h2 ⊢; linarith
  rw [hC1, hC2, hπ, pi]
  have hrd : ((r : ℝ) + 1) ≤ (d : ℝ) + 1 := by
    linarith [show (r : ℝ) ≤ d from by exact_mod_cast hr.le]
  have hE := E_le (q := (r : ℝ) + 1) (D := (d : ℝ) + 1) (k := j) (by positivity) hrd hd hj'
  have key : 1 / (j : ℝ) ^ 2 * (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((j + 1) * j * C0 /
      (((d : ℝ) + 1) * ((d : ℝ) + 2)))) + (-1 / (j : ℝ) ^ 2 - 2 * (((r : ℝ) + 1) / ((d : ℝ) + 1)) / j) *
      (((r : ℝ) + 1) * (j * C0 / ((d : ℝ) + 1))) + (((r : ℝ) + 1) / ((d : ℝ) + 1)) ^ 2 * C0 =
      C0 * (((r : ℝ) + 1) * ((r : ℝ) + 1 + 1) * (j + 1) / (((d : ℝ) + 1) * ((d : ℝ) + 1 + 1) * j)
        - ((r : ℝ) + 1) / (((d : ℝ) + 1) * j) - ((r : ℝ) + 1) ^ 2 / ((d : ℝ) + 1) ^ 2) := by
    field_simp; ring
  rw [key]
  have : C0 / (4 * ((d : ℝ) + 2)) = C0 * (1 / (4 * ((d : ℝ) + 1 + 1))) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hE hC0

/-- squared rank deviation of `p` inside `S`. -/
noncomputable def Q (d j : ℕ) (S : Finset ℕ) (p : ℕ) : ℝ := ((p : ℝ) / j - pi d (rk S p)) ^ 2

theorem Q_nonneg (d j : ℕ) (S : Finset ℕ) (p : ℕ) : 0 ≤ Q d j S p := sq_nonneg _

/-- **Summed variance.** -/
theorem var_sum {j d : ℕ} (hj : 1 ≤ j) :
    ∑ S ∈ (Finset.Ico 1 j).powersetCard d, ∑ p ∈ S, Q d j S p ≤
      d * ((j - 1).choose d : ℝ) / (4 * ((d : ℝ) + 2)) := by
  have e : ∀ S ∈ (Finset.Ico 1 j).powersetCard d, ∑ p ∈ S, Q d j S p =
      ∑ r ∈ Finset.range d, ∑ p ∈ S, (if rk S p = r then (1 : ℝ) else 0) *
        ((p : ℝ) / j - pi d r) ^ 2 := by
    intro S hS
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hr : rk S p < d := (Finset.mem_powersetCard.mp hS).2 ▸ Erdos41D4.rk_lt hp
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hr, Q]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  have h : ∀ r ∈ Finset.range d, ∑ S ∈ (Finset.Ico 1 j).powersetCard d, ∑ p ∈ S,
      (if rk S p = r then (1 : ℝ) else 0) * ((p : ℝ) / j - pi d r) ^ 2 ≤
      ((j - 1).choose d : ℝ) / (4 * ((d : ℝ) + 2)) := by
    intro r hr
    have := var_rank (j := j) (d := d) (r := r) hj (Finset.mem_range.mp hr)
    refine le_trans (le_of_eq ?_) this
    simp only [N]
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- each element of a `d`-set lies in `d - 1` ordered off-diagonal pairs in each position. -/
theorem offDiag_Q (d j : ℕ) (S : Finset ℕ) (hS : S.card = d) :
    ∑ x ∈ S.offDiag, (Q d j S x.1 + Q d j S x.2) = 2 * ((d : ℝ) - 1) * ∑ p ∈ S, Q d j S p := by
  have h := Finset.sum_product (s := S) (t := S) (f := fun x => Q d j S x.1 + Q d j S x.2)
  rw [← Finset.diag_union_offDiag S, Finset.sum_union (Finset.disjoint_diag_offDiag S),
    Finset.sum_diag] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hS] at h
  rw [← Finset.mul_sum] at h
  rw [Finset.sum_add_distrib]
  linarith

/-- **Penalized reverse tangent.** If `P ≥ 0` and, for positive `s`, either the cap `τ u s ≤ 1`
holds or the tangent value is absorbed by `P`, then `λ(2τ + τ² s) - P ≤ hλ(s)`. -/
theorem rev_tangent_pen {u lm V τ s P : ℝ} (hu : 0 < u) (hlm : 0 ≤ lm)
    (hlmu : lm * (1 + 2 * u) ≤ u ^ 2) (hτ : 0 ≤ τ) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hpos : 0 < s → τ * u * s ≤ 1 ∨ lm * (2 * τ + τ ^ 2 * s) ≤ P)
    (hzero : s = 0 → 2 * lm * τ ≤ V) :
    lm * (2 * τ + τ ^ 2 * s) - P ≤ hl lm V s := by
  have h0 := hl_nonneg (s := s) hlm hV
  by_cases h : 0 < s ∧ ¬ τ * u * s ≤ 1
  · have := (hpos h.1).resolve_left h.2
    linarith
  · have ht := rev_tangent (V := V) hu hlm hlmu hτ (fun hs => by
      by_contra hc; exact h ⟨hs, hc⟩) hzero
    linarith

end Erdos41RankVar
