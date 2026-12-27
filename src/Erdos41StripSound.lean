import Erdos41StripCheck

/-! # Erdős Problem #41: soundness of `chkS`. PARTIAL result tooling. -/

open Finset

namespace Erdos41StripCheck

open Erdos41General Erdos41Reverse Erdos41Marginal Erdos41RankVar Erdos41RankCap Erdos41Strip
  Erdos41StripRow Erdos41StripCert

theorem cast_tsub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left]; have : (b : ℝ) ≤ a := by exact_mod_cast h
    linarith
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right]; · simp
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith

/-- block price. -/
noncomputable def gb (B : List Blk) (p : ℕ) : ℝ := ((B.getD p default).g : ℝ) * (10 ^ 13 / (50 * 10 ^ 12))
/-- the fixed price vector on ranks. -/
noncomputable def gp (B : List Blk) (r : ℕ) : ℝ := gb B (bl (E B) B.length r)

theorem gb_nonneg (B : List Blk) (p : ℕ) : 0 ≤ gb B p := by unfold gb; positivity

theorem gb_le {B : List Blk} (h : chkB 0 B = true) (p : ℕ) : gb B p ≤ 10 ^ 50 := by
  have : (B.getD p default).g ≤ 10 ^ 40 := by
    by_cases hp : p < B.length
    · exact (chk_get B 0 p h hp).2.2.2
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have h2 : ((B.getD p default).g : ℝ) ≤ 10 ^ 40 := by exact_mod_cast this
  unfold gb
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (by norm_num)

noncomputable def Kb : ℝ := 10 ^ 20 * (10 ^ 50 + 10 ^ 20 * 500 ^ 2)

theorem good_row {B : List Blk} {xs : List ℕ} {tn y lo hi : ℕ} (hB : chkB 0 B = true)
    (hS : chkS tn y lo hi B xs = true) {F f : ℝ} (hF : F * (1 + 9 / 50) + 1 / 10 ^ 5 ≤ tn / 10 ^ 6)
    (hf0 : 0 < f) (h1 : (lo : ℝ) / 10 ^ 8 ≤ f) (h2 : f ≤ (hi : ℝ) / 10 ^ 8) :
    ∃ A φ : ℕ → ℕ → ℝ, Adm (10 ^ 20) (640869 / 10 ^ 6) (9 / 50) 1000 (1 / 10 ^ 5) Kb (gp B) A φ f ∧
      F * (1 + 9 / 50) ≤ Val (10 ^ 20) (9 / 50) 1000 (1 / 10 ^ 5) (gp B) A φ f := by
  simp only [chkS, chkF, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨hl, c1, c2⟩ := hS
  set n := B.length with hnB
  set bk : ℕ → Blk × ℕ := fun p => (B.getD p default, xs.getD p 0) with hbk
  set a : ℕ → ℕ → ℝ := fun p q => (av y (bk p) (bk q) : ℝ) / 10 ^ 6 with ha
  set v : ℕ → ℕ → ℝ := fun p q => (vv y lo hi (bk p) (bk q) : ℝ) / 10 ^ 6 with hv
  have hEn : E B n = 10 ^ 20 := E_end hB
  have ha0 : ∀ p q, 0 ≤ a p q := fun p q => by simp only [ha]; positivity
  have haK : ∀ p q, a p q ≤ 500 := fun p q => by
    have : (av y (bk p) (bk q) : ℝ) ≤ 500000000 := by exact_mod_cast av_le _ _ _
    simp only [ha]; linarith
  have hv0 : ∀ p q, 0 ≤ v p q := fun p q => by simp only [hv]; positivity
  have hvH : ∀ p q, v p q ≤ 1000 := fun p q => by
    have : (vv y lo hi (bk p) (bk q) : ℝ) ≤ 10 ^ 9 := by exact_mod_cast vv_le _ _ _ _ _
    simp only [hv]; linarith
  have hvs : ∀ p q, v p q = v q p := fun p q => by simp only [hv]; rw [vv_symm]
  refine ⟨fun r s => a (bl (E B) n r) (bl (E B) n s), fun r s => v (bl (E B) n r) (bl (E B) n s),
    ⟨fun _ _ => hv0 _ _, fun _ _ => hvH _ _, ?_, ?_⟩, ?_⟩
  · -- the four-way cap
    intro r hr s hs
    have key : ∀ r < 10 ^ 20, (Erdos41RankVar.pi (10 ^ 20) r + 1 / 10 ^ 5) ^ 3 ≤
        ((bk (bl (E B) n r)).1.X : ℝ) / 10 ^ 8 := by
      intro r hr
      obtain ⟨b1, -, b3⟩ := bl_spec (E := E B) (E_zero B) (n := n) (r := r) (by rw [hEn]; exact hr)
      obtain ⟨g1, -⟩ := chk_get B 0 _ hB b1
      rw [Nat.zero_add] at g1
      set c := cu B (bl (E B) n r + 1) with hc
      have b3' : (r : ℝ) + 1 ≤ c * 10 ^ 13 := by
        rw [← T_cast]; exact_mod_cast b3
      have g1' : (((c : ℝ) * 10 ^ 5 + 10 ^ 7) ^ 3 * 10 ^ 8 : ℝ) ≤
          (bk (bl (E B) n r)).1.X * (10 ^ 12) ^ 3 := by exact_mod_cast g1
      have p1 : Erdos41RankVar.pi (10 ^ 20) r + 1 / 10 ^ 5 ≤ ((c : ℝ) * 10 ^ 5 + 10 ^ 7) / 10 ^ 12 := by
        unfold Erdos41RankVar.pi
        have : ((r : ℝ) + 1) / (((10 ^ 20 : ℕ) : ℝ) + 1) ≤ c * 10 ^ 13 / 10 ^ 20 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
          have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
          nlinarith
        refine (add_le_add_left this _).trans (le_of_eq ?_)
        ring
      have p0 : 0 ≤ Erdos41RankVar.pi (10 ^ 20) r + 1 / 10 ^ 5 := by unfold Erdos41RankVar.pi; positivity
      refine (pow_le_pow_left₀ p0 p1 3).trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have k1 := key r hr
    have k2 := key s hs
    set b := bk (bl (E B) n r) with hb
    set c := bk (bl (E B) n s) with hc
    have hcap := vv_cap y lo hi b c
    have hv1 := hv0 (bl (E B) n r) (bl (E B) n s)
    have fin : ∀ (m : ℕ) (Z : ℝ), min (min b.1.X c.1.X) (min (b.1.X + c.1.X - lo) hi) = m →
        Z ≤ (m : ℝ) / 10 ^ 8 → v (bl (E B) n r) (bl (E B) n s) * (640869 / 10 ^ 6) * Z ≤ 1 := by
      intro m Z hm hZ
      rw [hm] at hcap
      have hcap' : (vv y lo hi b c : ℝ) * (640869 * m) ≤ 10 ^ 20 := by exact_mod_cast hcap
      refine (mul_le_mul_of_nonneg_left hZ (by positivity)).trans ?_
      have : v (bl (E B) n r) (bl (E B) n s) = (vv y lo hi b c : ℝ) / 10 ^ 6 := rfl
      rw [this]; linarith
    rcases min_choice (min b.1.X c.1.X) (min (b.1.X + c.1.X - lo) hi) with h | h
    · rcases min_choice b.1.X c.1.X with h' | h'
      · exact Or.inl (fin _ _ (h.trans h') k1)
      · exact Or.inr (Or.inl (fin _ _ (h.trans h') k2))
    · rcases min_choice (b.1.X + c.1.X - lo) hi with h' | h'
      · refine Or.inr (Or.inr (Or.inl (fin _ _ (h.trans h') ?_)))
        have : ((b.1.X : ℝ) + c.1.X) - lo ≤ ((b.1.X + c.1.X - lo : ℕ) : ℝ) := by
          have : b.1.X + c.1.X ≤ (b.1.X + c.1.X - lo) + lo := le_tsub_add
          have : ((b.1.X : ℝ) + c.1.X) ≤ ((b.1.X + c.1.X - lo : ℕ) : ℝ) + lo := by exact_mod_cast this
          linarith
        linarith
      · exact Or.inr (Or.inr (Or.inr (fin _ _ (h.trans h') h2)))
  · -- the uniform bound on the uncovered price
    have : ∀ r ∈ range (10 ^ 20), Erdos41Strip.mis (10 ^ 20) (9 / 50) (gp B)
        (fun r s => a (bl (E B) n r) (bl (E B) n s)) (fun r s => v (bl (E B) n r) (bl (E B) n s)) r ≤
        10 ^ 50 + 10 ^ 20 * 500 ^ 2 := by
      intro r _
      unfold Erdos41Strip.mis
      refine max_le ?_ (by positivity)
      have q1 : gp B r ≤ 10 ^ 50 := gb_le hB _
      have q2 : 0 ≤ g2 (10 ^ 20) (fun r s => v (bl (E B) n r) (bl (E B) n s)) r := by
        unfold g2; exact sum_nonneg fun s _ => by positivity
      have q3 : gF (10 ^ 20) (fun r s => a (bl (E B) n r) (bl (E B) n s)) r ≤ 10 ^ 20 * 500 ^ 2 := by
        unfold gF
        have : ∀ s ∈ range (10 ^ 20), th (10 ^ 20) (fun r s => a (bl (E B) n r) (bl (E B) n s)) r s ^ 2
            - th (10 ^ 20) (fun r s => a (bl (E B) n r) (bl (E B) n s)) s r ^ 2 ≤ (500 : ℝ) ^ 2 := by
          intro s _
          have w1 : th (10 ^ 20) (fun r s => a (bl (E B) n r) (bl (E B) n s)) r s ^ 2 ≤ (500 : ℝ) ^ 2 := by
            unfold th; split_ifs
            · exact pow_le_pow_left₀ (ha0 _ _) (haK _ _) 2
            · norm_num
          have := sq_nonneg (th (10 ^ 20) (fun r s => a (bl (E B) n r) (bl (E B) n s)) s r)
          linarith
        refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
        rw [card_range, nsmul_eq_mul]; push_cast; ring
      have q4 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 50 / 2) q2
      change gp B r - (9 / 50 / 2 * g2 (10 ^ 20) (fun r s => v (bl (E B) n r) (bl (E B) n s)) r
        - gF (10 ^ 20) (fun r s => a (bl (E B) n r) (bl (E B) n s)) r) ≤ _
      generalize 9 / 50 / 2 * g2 (10 ^ 20) (fun r s => v (bl (E B) n r) (bl (E B) n s)) r = z1 at q4 ⊢
      generalize gF (10 ^ 20) (fun r s => a (bl (E B) n r) (bl (E B) n s)) r = z2 at q3 ⊢
      generalize gp B r = z3 at q1 ⊢
      linarith
    refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [card_range, nsmul_eq_mul]; unfold Kb; push_cast; ring
  · -- the value
    have hval := val_ge (E_mono B) (E_zero B) n (by rw [hEn]; norm_num) (lm := 9 / 50) (H := 1000)
      (Ka := 500) (δ := 1 / 10 ^ 5) (f := f) (by norm_num) hf0.le (gb B) a v haK hv0 hvH hvs
    rw [hEn] at hval
    refine le_trans ?_ hval
    have zs := fun g : Blk × ℕ → ℕ => lsum_zip g B xs hl
    set L := B.zip xs with hL
    have e1 : ∑ p ∈ range n, wd (E B) p * ∑ q ∈ range n, wd (E B) q * (2 * a p q + 9 / 50 * v p q) =
        10 ^ 26 / (50 * 10 ^ 6) * (s1 y lo hi L : ℝ) := by
      unfold s1; rw [zs, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Nat.cast_mul, zs, wd_eq, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [wd_eq]; simp only [ha, hv, hbk]; push_cast; ring
    have e2 : ∑ p ∈ range n, wd (E B) p * ∑ q ∈ range n, wd (E B) q *
        (a p q ^ 2 + 9 / 50 / 2 * v p q ^ 2) = 10 ^ 26 / (100 * 10 ^ 12) * (s2 y lo hi L : ℝ) := by
      unfold s2; rw [zs, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Nat.cast_mul, zs, wd_eq, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [wd_eq]; simp only [ha, hv, hbk]; push_cast; ring
    have e3 : 10 ^ 20 / (50 * 10 ^ 12) * (s3 L : ℝ) ≤ ∑ p ∈ range n, gb B p * ms (E B) (10 ^ 20) p := by
      unfold s3; rw [zs, mul_sum]
      refine sum_le_sum fun p hp => ?_
      have := mul_le_mul_of_nonneg_left (ms_bd hB (mem_range.mp hp)).1 (gb_nonneg B p)
      refine le_trans (le_of_eq ?_) this
      unfold gb; push_cast; ring
    have e4 : ∑ p ∈ range n, max (gb B p - Gb (E B) n (9 / 50) a v p) 0 * ms (E B) (10 ^ 20) p ≤
        10 ^ 20 / (50 * 10 ^ 12) * (s4 y lo hi L : ℝ) := by
      unfold s4; rw [zs, mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hg : max (gb B p - Gb (E B) n (9 / 50) a v p) 0 =
          10 ^ 13 / (50 * 10 ^ 12) * (hn y lo hi L (bk p) : ℝ) := by
        unfold hn
        rw [cast_tsub, mul_max_of_nonneg _ _ (by positivity), mul_zero]
        congr 1
        rw [Nat.cast_add, zs, zs]
        unfold Gb gb
        rw [mul_sub, mul_add, mul_sum, mul_sum, add_sub_assoc, sub_eq_add_neg]
        congr 1
        · simp only [hbk]; ring
        · rw [← sum_sub_distrib, ← sum_neg_distrib]
          refine sum_congr rfl fun q _ => ?_
          rw [wd_eq]; simp only [ha, hv, hbk]; push_cast; ring
      rw [hg]
      have := mul_le_mul_of_nonneg_left (ms_bd hB (mem_range.mp hp)).2
        (by positivity : (0 : ℝ) ≤ 10 ^ 13 / (50 * 10 ^ 12) * (hn y lo hi L (bk p) : ℝ))
      refine this.trans (le_of_eq ?_)
      simp only [hbk]; push_cast; ring
    rw [e1, e2]
    have e3' := mul_le_mul_of_nonneg_right e3 hf0.le
    generalize ∑ p ∈ range n, gb B p * ms (E B) (10 ^ 20) p = g3 at e3 e3' ⊢
    generalize ∑ p ∈ range n, max (gb B p - Gb (E B) n (9 / 50) a v p) 0 * ms (E B) (10 ^ 20) p = g4
      at e4 ⊢
    have c1' : (lo : ℝ) * 10 ^ 6 * (s2 y lo hi L) + 2 * 10 ^ 8 * (s4 y lo hi L)
        + 2 * tn * 10 ^ 14 * 50 * 10 ^ 12 * 10 ^ 8 ≤
        2 * 10 ^ 6 * 10 ^ 6 * 10 ^ 8 * (s1 y lo hi L) + 2 * lo * (s3 L) := by exact_mod_cast c1
    have c2' : (hi : ℝ) * 10 ^ 6 * (s2 y lo hi L) + 2 * 10 ^ 8 * (s4 y lo hi L)
        + 2 * tn * 10 ^ 14 * 50 * 10 ^ 12 * 10 ^ 8 ≤
        2 * 10 ^ 6 * 10 ^ 6 * 10 ^ 8 * (s1 y lo hi L) + 2 * hi * (s3 L) := by exact_mod_cast c2
    generalize (s1 y lo hi L : ℝ) = S1 at *
    generalize (s2 y lo hi L : ℝ) = S2 at *
    generalize (s3 L : ℝ) = S3 at *
    generalize (s4 y lo hi L : ℝ) = S4 at *
    -- affine in `f`
    have aff : f * 10 ^ 14 * S2 + 2 * 10 ^ 8 * S4 + 2 * tn * 10 ^ 14 * 50 * 10 ^ 12 * 10 ^ 8 ≤
        2 * 10 ^ 6 * 10 ^ 6 * 10 ^ 8 * S1 + 2 * 10 ^ 8 * f * S3 := by
      rcases le_total (10 ^ 6 * S2) (2 * S3) with h | h
      · have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h); linarith
      · have := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h); linarith
    have hDD : DD (10 ^ 20) = 10 ^ 20 * (10 ^ 20 - 1) := by unfold DD; push_cast; ring
    have hPn : Pn (10 ^ 20) 1000 (1 / 10 ^ 5) ≤ 3 / 10 ^ 5 := by unfold Pn; norm_num
    have htn : (0 : ℝ) ≤ tn := Nat.cast_nonneg _
    have hq : (tn : ℝ) / 10 ^ 6 - 1 / 10 ^ 14 ≤ (10 ^ 26 / (50 * 10 ^ 6) * S1 -
        (10 ^ 26 / (100 * 10 ^ 12) * S2 - g3) * f - g4 -
        ((10 ^ 20 : ℕ) : ℝ) * (2 * 500 + 9 / 50 * 1000 + 9 / 50 * 1000 ^ 2)) / DD (10 ^ 20) := by
      rw [hDD, le_div_iff₀ (by norm_num)]
      push_cast
      norm_num at aff e3' e4 ⊢
      linarith
    linarith

end Erdos41StripCheck
