import Mathlib

/-! Finite signed harmonic packing for the multiset B₃ application. -/

/-- The real reciprocal sum over the integers from `1` to `n`. -/
noncomputable def harmonicSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹

/-- Distinct destinations in `[1,n]` use at most the full harmonic budget. -/
theorem nat_harmonic_packing {α : Type*} (s : Finset α) (f : α → ℕ) (n : ℕ)
    (hf : Set.InjOn f (↑s : Set α)) (hb : ∀ a ∈ s, 1 ≤ f a ∧ f a ≤ n) :
    (∑ a ∈ s, (f a : ℝ)⁻¹) ≤ harmonicSum n := by
  classical
  have hsub : s.image f ⊆ Finset.Icc 1 n := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr (hb a ha)
  have himage : (∑ k ∈ s.image f, (k : ℝ)⁻¹) = ∑ a ∈ s, (f a : ℝ)⁻¹ :=
    Finset.sum_image (fun _ ha _ hb' hab => hf ha hb' hab)
  unfold harmonicSum
  rw [← himage]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => inv_nonneg.mpr (Nat.cast_nonneg k))

/-- Positive outputs receive reciprocal weight, negative outputs receive the
weighted reciprocal of their magnitude, and zero receives weight zero. -/
noncomputable def signedReciprocal (lam : ℝ) (z : ℤ) : ℝ :=
  if 0 < z then (z : ℝ)⁻¹ else if z < 0 then lam * (-(z : ℝ))⁻¹ else 0

private theorem int_harmonic_packing_of_pos {α : Type*} (s : Finset α) (f : α → ℤ)
    (n : ℕ) (hf : Set.InjOn f (↑s : Set α))
    (hb : ∀ a ∈ s, 0 < f a ∧ f a ≤ (n : ℤ)) :
    (∑ a ∈ s, (f a : ℝ)⁻¹) ≤ harmonicSum n := by
  have hc (a : α) (ha : a ∈ s) : ((f a).toNat : ℤ) = f a :=
    Int.toNat_of_nonneg (hb a ha).1.le
  have hi : Set.InjOn (fun a => (f a).toNat) (↑s : Set α) := by
    intro a ha b hb' hab
    apply hf ha hb'
    simpa only [hc a ha, hc b hb'] using congrArg (fun k : ℕ => (k : ℤ)) hab
  have hr (a : α) (ha : a ∈ s) : 1 ≤ (f a).toNat ∧ (f a).toNat ≤ n := by
    have h := hb a ha
    have h' := hc a ha
    omega
  convert nat_harmonic_packing s (fun a => (f a).toNat) n hi hr using 1
  apply Finset.sum_congr rfl
  intro a ha
  have h := congrArg (fun z : ℤ => (z : ℝ)) (hc a ha)
  rw [Int.cast_natCast] at h
  rw [h]

/-- A finite set of configurations with distinct signed outputs spends at most
`H_p + lam * H_n` when all outputs belong to `[-n, p]`. -/
theorem signed_harmonic_packing {α : Type*} (s : Finset α) (f : α → ℤ)
    (p n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (hf : Set.InjOn f (↑s : Set α))
    (hb : ∀ a ∈ s, -(n : ℤ) ≤ f a ∧ f a ≤ (p : ℤ)) :
    (∑ a ∈ s, signedReciprocal lam (f a)) ≤ harmonicSum p + lam * harmonicSum n := by
  have hpos := int_harmonic_packing_of_pos (s.filter fun a => 0 < f a) f p
    (fun _ ha _ hb hab => hf (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
    (fun a ha => by
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp ha
      exact ⟨ht, (hb a hs).2⟩)
  have hneg := int_harmonic_packing_of_pos (s.filter fun a => f a < 0) (fun a => - f a) n
    (fun _ ha _ hb hab => hf (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (neg_inj.mp hab))
    (fun a ha => by
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp ha
      exact ⟨neg_pos.mpr ht, neg_le.mp (hb a hs).1⟩)
  have heq : (∑ a ∈ s, signedReciprocal lam (f a)) =
      (∑ a ∈ s with 0 < f a, (f a : ℝ)⁻¹) +
        lam * (∑ a ∈ s with f a < 0, ((- f a : ℤ) : ℝ)⁻¹) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases lt_trichotomy (f a) 0 with h | h | h
    · simp [signedReciprocal, h, not_lt_of_gt h]
    · simp [signedReciprocal, h]
    · simp [signedReciprocal, h, not_lt_of_gt h]
  rw [heq]
  exact add_le_add hpos (mul_le_mul_of_nonneg_left hneg hlam)
