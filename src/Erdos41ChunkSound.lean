import Erdos41ChunkCheck

/-!
# Erdős Problem #41: soundness of row-chunked evaluation for `s1`, `s2`, `s4` and `chkS`
Mathlib-free. PARTIAL result tooling; it does not settle `erdos_41`.
-/

namespace Erdos41ChunkCheck

open Erdos41StripCheck

/-! ## correctness of the packed row -/

theorem div_min (N a b : Nat) (ha : 0 < a) (hb : 0 < b) : min (N / a) (N / b) = N / max a b := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_right (Nat.div_le_div_left h ha)]
  · rw [Nat.max_eq_left h, Nat.min_eq_left (Nat.div_le_div_left h hb)]

theorem div_scale (x : Nat) : 10 ^ 14 / x = 10 ^ 20 / (1000000 * x) := by
  have h : (10 ^ 20 : Nat) = 1000000 * 10 ^ 14 := by decide
  rw [h, Nat.mul_div_mul_left _ _ (by decide)]

theorem vv_eq (y lo hi : Nat) (b c : Blk × Nat) : vv y lo hi b c =
    10 ^ 20 / max (1000000 * max (y - (b.2 + c.2)) 1) (max (10 ^ 11)
      (640869 * max (min (min b.1.X c.1.X) (min (b.1.X + c.1.X - lo) hi)) 1)) := by
  have h : (10 ^ 9 : Nat) = 10 ^ 20 / 10 ^ 11 := by decide
  unfold vv
  rw [div_scale, h]
  rw [div_min _ _ _ (by decide) (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _)))]
  rw [div_min _ _ _ (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _)))
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))]

/-- the value of `cell` in terms of the two tables. -/
def pk (A V C : Nat) : Nat := (A + 2 ^ 89) ^ 2 + 2 ^ 210 * ((V + 2 ^ 89) ^ 2 + 2 ^ 210 * C ^ 2)

theorem cell_eq (a d w z t s : Nat) : cell a d w z t s =
    w * pk (10 ^ 14 / (200000 + (a - z))) (10 ^ 20 / (10 ^ 11 + (t + (s - t))))
      (10 ^ 14 / (200000 + (z - d))) := rfl

theorem av_fwd (y : Nat) (b c : Blk × Nat) :
    10 ^ 14 / (200000 + (2 * y + b.2 - 200000 - (y + c.2))) = av y b c := by
  unfold av
  exact congrArg (10 ^ 14 / ·) (by omega)
theorem av_bwd (y : Nat) (b c : Blk × Nat) :
    10 ^ 14 / (200000 + (y + c.2 - (b.2 + 200000))) = av y c b := by
  unfold av
  exact congrArg (10 ^ 14 / ·) (by omega)

theorem vv_lo (y lo hi : Nat) (b c : Blk × Nat) (h : lo ≤ hi) (hb : ¬ lo < b.1.X) :
    (10 ^ 20 / (10 ^ 11 + ((1000000 * (y - b.2) - 100000000000 - 1000000 * c.2) +
      (640869 * b.1.X - 100000000000 - 640869 * (lo - c.1.X) -
        (1000000 * (y - b.2) - 100000000000 - 1000000 * c.2))))) = vv y lo hi b c := by
  rw [vv_eq]
  exact congrArg (10 ^ 20 / ·) (by omega)

theorem vv_hi (y lo hi : Nat) (b c : Blk × Nat) (hb : lo < b.1.X) :
    (10 ^ 20 / (10 ^ 11 + ((1000000 * (y - b.2) - 100000000000 - 1000000 * c.2) +
      (640869 * c.1.X - 100000000000 - (640869 * c.1.X - 100000000000 -
        (640869 * min b.1.X hi - 100000000000)) -
        (1000000 * (y - b.2) - 100000000000 - 1000000 * c.2))))) = vv y lo hi b c := by
  rw [vv_eq]
  exact congrArg (10 ^ 20 / ·) (by omega)

theorem ev_eq (y lo hi : Nat) (h : lo ≤ hi) (b : Blk × Nat) (L : List (Blk × Nat)) :
    ev (mkCols y lo L) (mkRow y lo hi b) =
      lsum (fun c => c.1.w * pk (av y b c) (vv y lo hi b c) (av y c b)) L := by
  by_cases hb : lo < b.1.X
  · have e : ev (mkCols y lo L) (mkRow y lo hi b) = evB (2 * y + b.2 - 200000) (b.2 + 200000)
        (1000000 * (y - b.2) - 100000000000) (640869 * min b.1.X hi - 100000000000) (mkCols y lo L) := by
      simp [ev, mkRow, hb]
    rw [e]
    induction L with
    | nil => rfl
    | cons c t ih =>
      have ih := ih (by simp [ev, mkRow, hb])
      rw [lsum, ← ih, ← av_fwd, ← av_bwd, ← vv_hi y lo hi b c hb]; rfl
  · have e : ev (mkCols y lo L) (mkRow y lo hi b) = evA (2 * y + b.2 - 200000) (b.2 + 200000)
        (1000000 * (y - b.2) - 100000000000) (640869 * b.1.X - 100000000000) (mkCols y lo L) := by
      simp [ev, mkRow, hb]
    rw [e]
    induction L with
    | nil => rfl
    | cons c t ih =>
      have ih := ih (by simp [ev, mkRow, hb])
      rw [lsum, ← ih, ← av_fwd, ← av_bwd, ← vv_lo y lo hi b c h hb]; rfl

/-- the packed sum splits into the five shared totals. -/
theorem pk_split (w A V C : (Blk × Nat) → Nat) (L : List (Blk × Nat)) :
    lsum (fun c => w c * pk (A c) (V c) (C c)) L =
      lsum (fun c => w c * A c ^ 2) L + 2 ^ 90 * lsum (fun c => w c * A c) L + 2 ^ 178 * lsum w L +
      2 ^ 210 * (lsum (fun c => w c * V c ^ 2) L + 2 ^ 90 * lsum (fun c => w c * V c) L +
        2 ^ 178 * lsum w L + 2 ^ 210 * lsum (fun c => w c * C c ^ 2) L) := by
  induction L with
  | nil => simp [lsum]
  | cons c t ih =>
    have e : w c * pk (A c) (V c) (C c) = w c * A c ^ 2 + 2 ^ 90 * (w c * A c) + 2 ^ 178 * w c +
      2 ^ 210 * (w c * V c ^ 2 + 2 ^ 90 * (w c * V c) + 2 ^ 178 * w c + 2 ^ 210 * (w c * C c ^ 2)) := by
      unfold pk; grind
    simp only [lsum]; rw [ih, e]; omega

/-- unpacking under the magnitude bounds. -/
theorem unpack {A2 A1 V2 V1 C2 W e : Nat} (h1 : A2 < 2 ^ 90) (h2 : A1 < 2 ^ 88) (h3 : V2 < 2 ^ 90)
    (h4 : V1 < 2 ^ 88) (hW : W < 2 ^ 30)
    (he : e = A2 + 2 ^ 90 * A1 + 2 ^ 178 * W + 2 ^ 210 * (V2 + 2 ^ 90 * V1 + 2 ^ 178 * W + 2 ^ 210 * C2)) :
    e % 2 ^ 90 = A2 ∧ e / 2 ^ 90 % 2 ^ 88 = A1 ∧ e / 2 ^ 210 % 2 ^ 90 = V2 ∧
      e / 2 ^ 210 / 2 ^ 90 % 2 ^ 88 = V1 ∧ e / 2 ^ 210 / 2 ^ 210 = C2 := by
  have q : e / 2 ^ 210 = V2 + 2 ^ 90 * V1 + 2 ^ 178 * W + 2 ^ 210 * C2 := by omega
  rw [q]; subst he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem av_le' (y : Nat) (b c : Blk × Nat) : av y b c ≤ 500000000 := by
  unfold av
  exact Nat.le_trans (Nat.div_le_div_left (Nat.le_max_right _ 200000) (by decide)) (by decide)
theorem vv_le' (y lo hi : Nat) (b c : Blk × Nat) : vv y lo hi b c ≤ 1000000000 :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

/-- the original summands of `s1`, `s2`, `s4`. -/
def f1 (y lo hi : Nat) (L : List (Blk × Nat)) (b : Blk × Nat) : Nat :=
  b.1.w * lsum (fun c => c.1.w * (100 * av y b c + 9 * vv y lo hi b c)) L
def f2 (y lo hi : Nat) (L : List (Blk × Nat)) (b : Blk × Nat) : Nat :=
  b.1.w * lsum (fun c => c.1.w * (100 * av y b c ^ 2 + 9 * vv y lo hi b c ^ 2)) L
def f4 (y lo hi : Nat) (L : List (Blk × Nat)) (b : Blk × Nat) : Nat := hn y lo hi L b * b.1.mh

/-- one row: the packed evaluation gives the three original summands. -/
theorem row_eq {y lo hi : Nat} (h : lo ≤ hi) {L : List (Blk × Nat)} (hw : lsum (fun c => c.1.w) L ≤ 10 ^ 7)
    (b : Blk × Nat) :
    o1 (mkRow y lo hi b) (ev (mkCols y lo L) (mkRow y lo hi b)) = f1 y lo hi L b ∧
    o2 (mkRow y lo hi b) (ev (mkCols y lo L) (mkRow y lo hi b)) = f2 y lo hi L b ∧
    o4 (mkRow y lo hi b) (ev (mkCols y lo L) (mkRow y lo hi b)) = f4 y lo hi L b := by
  have ha := fun c => av_le' y b c
  have hv := fun c => vv_le' y lo hi b c
  have b1 := lsum_bound (fun c : Blk × Nat => c.1.w) (fun c => av y b c) _ ha L
  have b2 := lsum_bound (fun c : Blk × Nat => c.1.w) (fun c => av y b c ^ 2) _ (fun c => Nat.pow_le_pow_left (ha c) 2) L
  have b3 := lsum_bound (fun c : Blk × Nat => c.1.w) (fun c => vv y lo hi b c) _ hv L
  have b4 := lsum_bound (fun c : Blk × Nat => c.1.w) (fun c => vv y lo hi b c ^ 2) _ (fun c => Nat.pow_le_pow_left (hv c) 2) L
  obtain ⟨u1, u2, u3, u4, u5⟩ := unpack (by omega) (by omega) (by omega) (by omega) (by omega)
    ((ev_eq y lo hi h b L).trans (pk_split (fun c => c.1.w) _ _ _ L))
  refine ⟨?_, ?_, ?_⟩
  · unfold o1 f1; rw [u2, u4, lsum_lin]; rfl
  · unfold o2 f2; rw [u1, u3, lsum_lin]; rfl
  · unfold o4 f4 hn; rw [u1, u3, u5, lsum_smul, lsum_lin]; rfl

/-! ## chunks and their composition -/

/-- rows `i .. i+m-1` contribute `S1`, `S2`, `S4` to the three original sums. -/
def Seg (y lo hi : Nat) (L : List (Blk × Nat)) (i m S1 S2 S4 : Nat) : Prop :=
  lsum (f1 y lo hi L) ((L.drop i).take m) = S1 ∧ lsum (f2 y lo hi L) ((L.drop i).take m) = S2 ∧
    lsum (f4 y lo hi L) ((L.drop i).take m) = S4

theorem chunk_sound {y lo hi : Nat} (h : lo ≤ hi) {L : List (Blk × Nat)}
    (hw : lsum (fun c => c.1.w) L ≤ 10 ^ 7) : ∀ (R : List (Blk × Nat)) (a b c S1 S2 S4 : Nat),
    chunk (mkCols y lo L) (mkRows y lo hi R) a b c S1 S2 S4 = true →
    a + lsum (f1 y lo hi L) R = S1 ∧ b + lsum (f2 y lo hi L) R = S2 ∧ c + lsum (f4 y lo hi L) R = S4
  | [], a, b, c, S1, S2, S4, hc => by
    simp only [mkRows, List.map_nil, chunk, Bool.and_eq_true] at hc
    exact ⟨Nat.eq_of_beq_eq_true hc.1, Nat.eq_of_beq_eq_true hc.2.1, Nat.eq_of_beq_eq_true hc.2.2⟩
  | r :: t, a, b, c, S1, S2, S4, hc => by
    have ih := chunk_sound h hw t _ _ _ _ _ _ hc
    obtain ⟨e1, e2, e3⟩ := row_eq h hw r
    rw [e1, e2, e3] at ih
    simp only [lsum, ← Nat.add_assoc]; exact ih

theorem lsum_zip_w : ∀ (B : List Blk) (xs : List Nat), lsum (fun c => c.1.w) (B.zip xs) ≤ lsum Blk.w B
  | [], _ => by simp [lsum]
  | _ :: _, [] => by simp [lsum]
  | b :: t, x :: xs => by
    have := lsum_zip_w t xs
    simp only [List.zip_cons_cons, lsum]; omega

theorem seg_of_chunk {B : List Blk} {xs : List Nat} {y lo hi i m S1 S2 S4 : Nat} {cs : List Col} {rs : List Row}
    (h : lo ≤ hi) (hw : lsum Blk.w B ≤ 10 ^ 7) (hc : mkCols y lo (B.zip xs) = cs)
    (hr : mkRows y lo hi (((B.zip xs).drop i).take m) = rs) (hk : chunk cs rs 0 0 0 S1 S2 S4 = true) :
    Seg y lo hi (B.zip xs) i m S1 S2 S4 := by
  subst hc hr
  have := chunk_sound h (Nat.le_trans (lsum_zip_w B xs) hw) _ _ _ _ _ _ _ hk
  simpa only [Seg, Nat.zero_add] using this

theorem Seg.join {y lo hi i m m' a b c a' b' c' T1 T2 T4 : Nat} {L : List (Blk × Nat)}
    (h : Seg y lo hi L i m a b c) (h' : Seg y lo hi L (i + m) m' a' b' c')
    (e1 : a + a' = T1) (e2 : b + b' = T2) (e4 : c + c' = T4) : Seg y lo hi L i (m + m') T1 T2 T4 := by
  obtain ⟨p1, p2, p4⟩ := h
  obtain ⟨q1, q2, q4⟩ := h'
  exact ⟨by rw [lsum_slice, p1, q1, e1], by rw [lsum_slice, p2, q2, e2], by rw [lsum_slice, p4, q4, e4]⟩

theorem Seg.sums {B : List Blk} {xs : List Nat} {y lo hi n S1 S2 S4 : Nat}
    (h : Seg y lo hi (B.zip xs) 0 n S1 S2 S4) (hn : B.length ≤ n) :
    s1 y lo hi (B.zip xs) = S1 ∧ s2 y lo hi (B.zip xs) = S2 ∧ s4 y lo hi (B.zip xs) = S4 := by
  have hl : (((B.zip xs).drop 0).take n) = B.zip xs := by
    rw [List.drop_zero, List.take_of_length_le]; simp only [List.length_zip]; omega
  unfold Seg at h; rw [hl] at h; exact h

theorem Seg.sum1 {B : List Blk} {xs : List Nat} {y lo hi n S1 S2 S4 : Nat}
    (h : Seg y lo hi (B.zip xs) 0 n S1 S2 S4) (hn : B.length ≤ n) : s1 y lo hi (B.zip xs) = S1 := (h.sums hn).1
theorem Seg.sum2 {B : List Blk} {xs : List Nat} {y lo hi n S1 S2 S4 : Nat}
    (h : Seg y lo hi (B.zip xs) 0 n S1 S2 S4) (hn : B.length ≤ n) : s2 y lo hi (B.zip xs) = S2 := (h.sums hn).2.1
theorem Seg.sum4 {B : List Blk} {xs : List Nat} {y lo hi n S1 S2 S4 : Nat}
    (h : Seg y lo hi (B.zip xs) 0 n S1 S2 S4) (hn : B.length ≤ n) : s4 y lo hi (B.zip xs) = S4 := (h.sums hn).2.2

/-- the chunked evaluation establishes the unchanged predicate `chkS` (Mathlib-free form of `chkS_of`). -/
theorem chkS_of_seg {tn y lo hi n S1 S2 S3 S4 : Nat} {B : List Blk} {xs : List Nat} (h0 : xs.length = B.length)
    (h : Seg y lo hi (B.zip xs) 0 n S1 S2 S4) (hn : B.length ≤ n) (h3 : s3 (B.zip xs) = S3)
    (a : chkF tn lo S1 S2 S3 S4 = true) (b : chkF tn hi S1 S2 S3 S4 = true) : chkS tn y lo hi B xs = true := by
  unfold chkS; rw [h.sum1 hn, h.sum2 hn, h3, h.sum4 hn, a, b]; simp [h0]

end Erdos41ChunkCheck
