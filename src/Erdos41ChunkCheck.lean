import Erdos41StripDefs

/-!
# Erdős Problem #41: row-chunked, shared-division evaluation of `chkS`

Mathlib-free. The predicate `Erdos41StripCheck.chkS` is unchanged; this file only proves that its four sums can be
obtained from chunks of rows, where a cell costs three divisions instead of the seven table evaluations of `s1`, `s2`, `s4`.
PARTIAL result tooling; it does not settle `erdos_41`.
-/

namespace Erdos41ChunkCheck

open Erdos41StripCheck

/-! ## additivity of `lsum` -/

theorem lsum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    lsum f (xs ++ ys) = lsum f xs + lsum f ys := by
  induction xs with
  | nil => simp [lsum]
  | cons b t ih => simp [lsum, ih, Nat.add_assoc]

theorem lsum_take_drop {α : Type} (f : α → Nat) (k : Nat) (L : List α) :
    lsum f L = lsum f (L.take k) + lsum f (L.drop k) := by
  rw [← lsum_append, List.take_append_drop]

/-- consecutive slices. -/
theorem lsum_slice {α : Type} (f : α → Nat) (i n m : Nat) (L : List α) :
    lsum f ((L.drop i).take (n + m)) = lsum f ((L.drop i).take n) + lsum f ((L.drop (i + n)).take m) := by
  rw [← lsum_append, List.take_add, List.drop_drop]

theorem lsum_lin {α : Type} (w f g : α → Nat) (a b : Nat) (L : List α) :
    lsum (fun c => w c * (a * f c + b * g c)) L =
      a * lsum (fun c => w c * f c) L + b * lsum (fun c => w c * g c) L := by
  induction L with
  | nil => simp [lsum]
  | cons c t ih =>
    simp only [lsum]; rw [ih]; simp only [Nat.mul_add, Nat.mul_left_comm (w c)]; omega

theorem lsum_smul {α : Type} (w f : α → Nat) (a : Nat) (L : List α) :
    lsum (fun c => w c * (a * f c)) L = a * lsum (fun c => w c * f c) L := by
  induction L with
  | nil => simp [lsum]
  | cons c t ih => simp only [lsum, ih, Nat.mul_add, Nat.mul_left_comm (w c)]

theorem lsum_bound {α : Type} (w f : α → Nat) (K : Nat) (h : ∀ c, f c ≤ K) (L : List α) :
    lsum (fun c => w c * f c) L ≤ lsum w L * K := by
  induction L with
  | nil => simp [lsum]
  | cons c t ih =>
    simp only [lsum, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h c)) ih

/-! ## literal column and row data -/

/-- columns: width, `y + x`, `10^6 x`, `640869 (lo - X)`, `640869 X - 10^11`. -/
structure Col where
  w : Nat
  z : Nat
  p : Nat
  l : Nat
  q : Nat
  deriving DecidableEq

def mkCol (y lo : Nat) (c : Blk × Nat) : Col :=
  ⟨c.1.w, y + c.2, 1000000 * c.2, 640869 * (lo - c.1.X), 640869 * c.1.X - 100000000000⟩

def mkCols (y lo : Nat) (L : List (Blk × Nat)) : List Col := L.map (mkCol y lo)

/-- rows: width, price, upper mass, and the row constants of the three tables. `k` marks `lo < X`. -/
structure Row where
  w : Nat
  g : Nat
  m : Nat
  a : Nat
  d : Nat
  p : Nat
  r : Nat
  k : Bool
  deriving DecidableEq

def mkRow (y lo hi : Nat) (b : Blk × Nat) : Row :=
  ⟨b.1.w, b.1.g, b.1.mh, 2 * y + b.2 - 200000, b.2 + 200000, 1000000 * (y - b.2) - 100000000000,
    640869 * (bif decide (lo < b.1.X) then min b.1.X hi else b.1.X) - 100000000000, decide (lo < b.1.X)⟩

def mkRows (y lo hi : Nat) (L : List (Blk × Nat)) : List Row := L.map (mkRow y lo hi)

/-! ## fused row evaluation (raw literals and `Nat` operations only, for cheap reduction) -/

/-- `w * ((a + 2^89)^2 + 2^210 * ((v + 2^89)^2 + 2^210 * a'^2))` with `v = 10^20 / (10^11 + max t s)`. -/
@[reducible] def cell (a d w z t s : Nat) : Nat :=
  Nat.mul w (Nat.add
    (Nat.pow (Nat.add (Nat.div (nat_lit 100000000000000) (Nat.add (nat_lit 200000) (Nat.sub a z)))
      (nat_lit 618970019642690137449562112)) (nat_lit 2))
    (Nat.mul (nat_lit 1645504557321206042154969182557350504982735865633579863348609024)
      (Nat.add
        (Nat.pow (Nat.add (Nat.div (nat_lit 100000000000000000000)
          (Nat.add (nat_lit 100000000000) (Nat.add t (Nat.sub s t))))
          (nat_lit 618970019642690137449562112)) (nat_lit 2))
        (Nat.mul (nat_lit 1645504557321206042154969182557350504982735865633579863348609024)
          (Nat.pow (Nat.div (nat_lit 100000000000000) (Nat.add (nat_lit 200000) (Nat.sub z d))) (nat_lit 2))))))

/-- row with `X ≤ lo`. -/
noncomputable def evA (a d p r : Nat) (cs : List Col) : Nat :=
  List.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun c _ ih => Col.rec (motive := fun _ => Nat)
      (fun w z p' l _ => Nat.add (cell a d w z (Nat.sub p p') (Nat.sub r l)) ih) c) cs

/-- row with `lo < X`. -/
noncomputable def evB (a d p r : Nat) (cs : List Col) : Nat :=
  List.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun c _ ih => Col.rec (motive := fun _ => Nat)
      (fun w z p' _ q => Nat.add (cell a d w z (Nat.sub p p') (Nat.sub q (Nat.sub q r))) ih) c) cs

noncomputable def ev (cs : List Col) (b : Row) : Nat :=
  Bool.rec (motive := fun _ => Nat) (evA b.a b.d b.p b.r cs) (evB b.a b.d b.p b.r cs) b.k

/-- the three row outputs from the packed row sum. -/
def o1 (b : Row) (e : Nat) : Nat := b.w * (100 * (e / 2 ^ 90 % 2 ^ 88) + 9 * (e / 2 ^ 210 / 2 ^ 90 % 2 ^ 88))
def o2 (b : Row) (e : Nat) : Nat := b.w * (100 * (e % 2 ^ 90) + 9 * (e / 2 ^ 210 % 2 ^ 90))
def o4 (b : Row) (e : Nat) : Nat :=
  ((b.g + 50 * (e % 2 ^ 90)) - (9 * (e / 2 ^ 210 % 2 ^ 90) + 50 * (e / 2 ^ 210 / 2 ^ 210))) * b.m

/-- evaluate a list of rows against all columns and compare with three literals. -/
noncomputable def chunk (cs : List Col) : List Row → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], a, b, c, S1, S2, S4 => Nat.beq a S1 && (Nat.beq b S2 && Nat.beq c S4)
  | r :: t, a, b, c, S1, S2, S4 =>
    chunk cs t (Nat.add a (o1 r (ev cs r))) (Nat.add b (o2 r (ev cs r))) (Nat.add c (o4 r (ev cs r))) S1 S2 S4

end Erdos41ChunkCheck
