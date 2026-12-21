import Mathlib

/-! Core geometry for the Cantor-shell continuum relaxation of Erdős #41. -/
namespace CantorGeometry

abbrev B : ℝ := 1073741824
abbrev D : ℝ := 4194304
noncomputable abbrev U : ℝ := 129 / 256

-- One digit, including its jitter, occupies [0, D-3/4].
theorem digit_bounds (d : ℕ) (hd : d < 4194304) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1/4) :
    0 ≤ (d : ℝ) + u ∧ (d : ℝ) + u ≤ D - 3/4 := by
  have hdn : d ≤ 4194303 := by omega
  have hdc : (d : ℝ) ≤ 4194303 := by exact_mod_cast hdn
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  exact ⟨by linarith, by dsimp [D]; linarith⟩

-- Numerical bound for the full geometric tail after factoring out the digit scale.
theorem tail_budget : (D - 3/4) / (B - 1) < (1 : ℝ)/256 := by
  norm_num [B, D]

-- The common prefix cancels; r₁,r₂ are the scaled remainders after the first differing digit.
theorem first_digit_gap (d e : ℕ) (hde : d < e) (he : e < 4194304)
    (u v r₁ r₂ t : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/4)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1/4) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1/256)
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1/256) (ht : 0 ≤ t) :
    (191/256 : ℝ) * t ≤ t * (((e : ℝ) + v + r₂) - ((d : ℝ) + u + r₁)) ∧
      t * (((e : ℝ) + v + r₂) - ((d : ℝ) + u + r₁)) ≤ D * t := by
  have hd : d < 4194304 := lt_trans hde he
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hen : e ≤ 4194303 := by omega
  have he1 : (e : ℝ) ≤ 4194303 := by exact_mod_cast hen
  have hstepN : d + 1 ≤ e := hde
  have hstep : (d : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast hstepN
  have hlo : (191/256 : ℝ) ≤ ((e : ℝ) + v + r₂) - ((d : ℝ) + u + r₁) := by linarith
  have hhi : ((e : ℝ) + v + r₂) - ((d : ℝ) + u + r₁) ≤ D := by dsimp [D]; linarith
  exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left hlo ht,
    by simpa [mul_comm] using mul_le_mul_of_nonneg_left hhi ht⟩

def InShell (w t : ℝ) : Prop := t / 2 ≤ w ∧ w ≤ U * t

def DigitGap (v t : ℝ) : Prop := (191/256 : ℝ) * t ≤ v ∧ v ≤ D * t

theorem scale_step (i k : ℤ) (h : i < k) : B * B ^ i ≤ B ^ k := by
  have hi : i + 1 ≤ k := by omega
  have hm : B ^ (i + 1) ≤ B ^ k := zpow_le_zpow_right₀ (by norm_num [B]) hi
  rw [zpow_add_one₀ (by norm_num [B])] at hm
  simpa [mul_comm] using hm

theorem same_shell_gap_nonresonance {s v : ℝ} {i k : ℤ}
    (hs : InShell s (B ^ i)) (hv : DigitGap v (B ^ k)) : s / 4 ≤ |s - v| := by
  obtain ⟨hsl, hsu⟩ := hs
  obtain ⟨hvl, hvu⟩ := hv
  by_cases hik : i ≤ k
  · have hpow : B ^ i ≤ B ^ k := zpow_le_zpow_right₀ (by norm_num [B]) hik
    have hp : 0 ≤ B ^ i := by positivity
    have h : (5/4 : ℝ) * s ≤ v := by dsimp [U] at hsu; linarith
    have ha : v - s ≤ |s - v| := by simpa [neg_sub] using neg_le_abs (s - v)
    linarith
  · have hst := scale_step k i (by omega)
    have hp : 0 ≤ B ^ k := by positivity
    have h : v ≤ (3/4 : ℝ) * s := by dsimp [B, D] at *; linarith
    have ha := le_abs_self (s - v)
    linarith

theorem shells_ordered {x y : ℝ} {i j : ℤ}
    (hx : InShell x (B ^ i)) (hy : InShell y (B ^ j)) (hij : i < j) :
    2*x ≤ (3/4 : ℝ) * y := by
  obtain ⟨_, hxu⟩ := hx
  obtain ⟨hyl, _⟩ := hy
  have hst := scale_step i j hij
  have hp : 0 ≤ B ^ i := by positivity
  dsimp [U, B] at *
  linarith

-- Only the same-shell case needs digit information.
theorem nonresonance {s y x : ℝ} {i j k : ℤ} (hsy : s ≤ y)
    (hs : InShell s (B ^ i)) (hy : InShell y (B ^ j)) (hx : InShell x (B ^ k))
    (hdigit : j = k → y < x → ∃ m : ℤ, DigitGap (x-y) (B ^ m)) :
    s/4 ≤ |s+y-x| := by
  have hp (n : ℤ) : 0 < B ^ n := by positivity
  have hs0 : 0 ≤ s := le_trans (by linarith [hp i]) hs.1
  by_cases hxy : x ≤ y
  · have ha := le_abs_self (s+y-x)
    linarith
  have hlt : y < x := lt_of_not_ge hxy
  rcases lt_trichotomy k j with hkj | hkj | hjk
  · have ho := shells_ordered hx hy hkj
    have hy0 := hy.1
    linarith [hp j]
  · obtain ⟨m, hm⟩ := hdigit hkj.symm hlt
    convert same_shell_gap_nonresonance hs hm using 1 <;> ring_nf
  · have ho := shells_ordered hy hx hjk
    have ha : x-(s+y) ≤ |s+y-x| := by simpa [neg_sub] using neg_le_abs (s+y-x)
    have hx0 := hx.1
    linarith [hp k]

-- Integer-place counting bracket: the sorted first index has only r+2 candidates.
theorem spread_bracket {a c n : ℤ} {z : ℝ}
    (hzl : B ^ n ≤ |z|) (hzu : |z| < B ^ (n+1))
    (hlo : B ^ a / 8 ≤ |z|) (hhi : |z| ≤ 2 * B ^ c) :
    n - (c-a) ≤ a ∧ a ≤ n + 1 := by
  have hp (m : ℤ) : 0 < B ^ m := by positivity
  have hnc : n ≤ c := by
    by_contra! h
    have hstep := scale_step c n h
    dsimp [B] at *
    linarith [hp c]
  constructor
  · omega
  · by_contra! h
    have hstep := scale_step (n+1) a h
    dsimp [B] at *
    linarith [hp (n+1)]

end CantorGeometry

open CantorGeometry
