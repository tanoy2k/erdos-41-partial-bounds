/-!
# Erdős Problem #41: all-`ℕ` strip checker definitions (Mathlib-free, keeping data modules lightweight)
`N = 10^7` rank units, `T = 10^13`, `D = N T = 10^20`, `λ = 9/50`, `u = 640869/10^6`, `δ = 10⁻⁵`, `H = 1000`,
vector scale `10^8`, table scale `10^6`. PARTIAL result tooling; it does not settle `erdos_41`.
-/

namespace Erdos41StripCheck

/-- block data: width, cube cap, price, lower and upper mass. -/
structure Blk where
  w : Nat
  X : Nat
  g : Nat
  ml : Nat
  mh : Nat

instance : Inhabited Blk := ⟨⟨0, 0, 0, 0, 0⟩⟩

def T : Nat := 10 ^ 13
def Q4N (k : Nat) : Nat := k * (k + 1) * (k + 2) * (k + 3)
def PD : Nat := (10 ^ 20 + 1) * (10 ^ 20 + 2) * (10 ^ 20 + 3)

/-- geometry checks of the rank blocks. -/
def chkB : Nat → List Blk → Bool
  | s, [] => decide (s = 10 ^ 7)
  | s, b :: t => decide (((s + b.w) * 10 ^ 5 + 10 ^ 7) ^ 3 * 10 ^ 8 ≤ b.X * (10 ^ 12) ^ 3)
      && decide (Q4N (s * T) * 10 ^ 6 + 4 * b.ml * T * PD ≤ Q4N ((s + b.w) * T) * 10 ^ 6)
      && decide (Q4N ((s + b.w) * T) * 10 ^ 6 ≤ Q4N (s * T) * 10 ^ 6 + 4 * b.mh * T * PD)
      && decide (b.g ≤ 10 ^ 40) && chkB (s + b.w) t

def lsum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | b :: t => f b + lsum f t

/-- forward table (units `10⁻⁶`), `y + x_p - x_q` floored at `1/500`. -/
def av (y : Nat) (b c : Blk × Nat) : Nat := 10 ^ 14 / max (y + b.2 - c.2) 200000
/-- reverse table (units `10⁻⁶`). -/
def vv (y lo hi : Nat) (b c : Blk × Nat) : Nat :=
  min (10 ^ 14 / max (y - (b.2 + c.2)) 1) (min (10 ^ 9)
    (10 ^ 20 / (640869 * max (min (min b.1.X c.1.X) (min (b.1.X + c.1.X - lo) hi)) 1)))

def s1 (y lo hi : Nat) (L : List (Blk × Nat)) : Nat :=
  lsum (fun b => b.1.w * lsum (fun c => c.1.w * (100 * av y b c + 9 * vv y lo hi b c)) L) L
def s2 (y lo hi : Nat) (L : List (Blk × Nat)) : Nat :=
  lsum (fun b => b.1.w * lsum (fun c => c.1.w * (100 * av y b c ^ 2 + 9 * vv y lo hi b c ^ 2)) L) L
def hn (y lo hi : Nat) (L : List (Blk × Nat)) (b : Blk × Nat) : Nat :=
  (b.1.g + lsum (fun c => c.1.w * (50 * av y b c ^ 2)) L)
    - lsum (fun c => c.1.w * (9 * vv y lo hi b c ^ 2 + 50 * av y c b ^ 2)) L
def s3 (L : List (Blk × Nat)) : Nat := lsum (fun b => b.1.g * b.1.ml) L
def s4 (y lo hi : Nat) (L : List (Blk × Nat)) : Nat := lsum (fun b => hn y lo hi L b * b.1.mh) L

/-- the strip inequality at `f = z/10^8`, target `tn/10^6`. -/
def chkF (tn z S1 S2 S3 S4 : Nat) : Bool :=
  decide (z * 10 ^ 6 * S2 + 2 * 10 ^ 8 * S4 + 2 * tn * 10 ^ 14 * 50 * 10 ^ 12 * 10 ^ 8 ≤
    2 * 10 ^ 6 * 10 ^ 6 * 10 ^ 8 * S1 + 2 * z * S3)

def chkS (tn y lo hi : Nat) (B : List Blk) (xs : List Nat) : Bool :=
  decide (xs.length = B.length) &&
    (chkF tn lo (s1 y lo hi (B.zip xs)) (s2 y lo hi (B.zip xs)) (s3 (B.zip xs)) (s4 y lo hi (B.zip xs))
    && chkF tn hi (s1 y lo hi (B.zip xs)) (s2 y lo hi (B.zip xs)) (s3 (B.zip xs)) (s4 y lo hi (B.zip xs)))

end Erdos41StripCheck
