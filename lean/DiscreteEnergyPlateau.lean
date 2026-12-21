import Mathlib

open BigOperators
namespace DiscreteEnergyPlateau

/-- A finite translation/permutation preserves autocorrelation on an L² plateau.
The Pythagorean input is the exact one for nested cell averages. -/
theorem finite_plateau_correlation {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (f g : ι → ℝ)
    (hcoarse : (7 / 8 : ℝ) * (∑ i, f i ^ 2) ≤ ∑ i, f i * f (σ i))
    (hplateau : (∑ i, (g i - f i) ^ 2) ≤ (∑ i, f i ^ 2) / 16)
    (hproj : (∑ i, g i ^ 2) = (∑ i, f i ^ 2) + ∑ i, (g i - f i) ^ 2) :
    (∑ i, f i ^ 2) / 2 ≤ ∑ i, g i * g (σ i) := by
  have hf : (∑ i, f (σ i) ^ 2) = ∑ i, f i ^ 2 := Equiv.sum_comp σ (fun i => f i ^ 2)
  have hg : (∑ i, g (σ i) ^ 2) = ∑ i, g i ^ 2 := Equiv.sum_comp σ (fun i => g i ^ 2)
  have he : (∑ i, (g (σ i) - f (σ i)) ^ 2) = ∑ i, (g i - f i) ^ 2 :=
    Equiv.sum_comp σ (fun i => (g i - f i) ^ 2)
  have expand (u : ι → ℝ) :
      (∑ i, (u i - u (σ i)) ^ 2) =
      (∑ i, u i ^ 2) + (∑ i, u (σ i) ^ 2) - 2 * (∑ i, u i * u (σ i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hstep : (∑ i, (g i - g (σ i)) ^ 2) ≤
      2 * (∑ i, (f i - f (σ i)) ^ 2) + 8 * (∑ i, (g i - f i) ^ 2) := by
    have hpoint (i : ι) : (g i - g (σ i)) ^ 2 ≤
         2 * (f i - f (σ i)) ^ 2 + 4 * (g i - f i) ^ 2 + 4 * (g (σ i) - f (σ i)) ^ 2 := by
      have h₁ := sq_nonneg ((f i - f (σ i)) - ((g i - f i) - (g (σ i) - f (σ i))))
      have h₂ := sq_nonneg ((g i - f i) + (g (σ i) - f (σ i)))
      linarith only [h₁, h₂]
    calc
      _ ≤ ∑ i, (2 * (f i - f (σ i)) ^ 2 + 4 * (g i - f i) ^ 2 + 4 * (g (σ i) - f (σ i)) ^ 2) :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, he]; ring
  rw [expand g, expand f, hg, hf] at hstep
  have hnonneg : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Integer bridge: a pair represented at a translated overlap of two
length-`L` cells is within the strict output window of half-width `2*L`. -/
theorem cell_overlap_output {a b y x t s L : ℤ}
    (hya : a ≤ y) (hyb : y < a + L) (hxa : b ≤ x) (hxb : x < b + L)
    (hta : a ≤ t) (htb : t < a + L) (hara : b ≤ t + s) (harb : t + s < b + L) :
    |s + y - x| < 2 * L := by
  rw [abs_lt]
  omega

end DiscreteEnergyPlateau
open DiscreteEnergyPlateau
