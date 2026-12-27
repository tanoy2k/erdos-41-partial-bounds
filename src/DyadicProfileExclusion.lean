import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Erdos41Dyadic

theorem cube_span {p q R H N : ℕ} (hq : q ≤ 6 * R) (hpq : p ≤ q)
    (hspan : p ^ 3 + 2 * H ≤ q ^ 3) (hcount : q ≤ p + N + 1) :
    2 * H ≤ 108 * R ^ 2 * (N + 1) := by
  have h1 : q ^ 2 ≤ 36 * R ^ 2 := by
    have := Nat.pow_le_pow_left hq 2
    nlinarith [this]
  have h2 : q * p ≤ q ^ 2 := by nlinarith [Nat.mul_le_mul_left q hpq]
  have h3 : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hpq 2
  have hs : q ^ 2 + q * p + p ^ 2 ≤ 108 * R ^ 2 := by omega
  have hid : q ^ 3 + p * (q ^ 2 + q * p + p ^ 2) = p ^ 3 + q * (q ^ 2 + q * p + p ^ 2) := by ring
  have hm : q * (q ^ 2 + q * p + p ^ 2) ≤ (p + N + 1) * (q ^ 2 + q * p + p ^ 2) :=
    Nat.mul_le_mul_right _ hcount
  have hexp : (p + N + 1) * (q ^ 2 + q * p + p ^ 2)
      = p * (q ^ 2 + q * p + p ^ 2) + (N + 1) * (q ^ 2 + q * p + p ^ 2) := by ring
  have h4 : 2 * H ≤ (N + 1) * (q ^ 2 + q * p + p ^ 2) := by omega
  have h5 : (N + 1) * (q ^ 2 + q * p + p ^ 2) ≤ (N + 1) * (108 * R ^ 2) :=
    Nat.mul_le_mul_left _ hs
  calc 2 * H ≤ (N + 1) * (108 * R ^ 2) := le_trans h4 h5
    _ = 108 * R ^ 2 * (N + 1) := by ring

/-! ### Admissible fibre in `l` via first cube exceedances -/

theorem ex_r (S H : ℕ) : ∃ r, S < r ^ 3 + H :=
  ⟨S + 1, by have := Nat.le_self_pow (n := 3) (by norm_num) (S + 1); omega⟩

theorem ex_q (S H : ℕ) : ∃ q, S + H < q ^ 3 :=
  ⟨S + H + 1, by have := Nat.le_self_pow (n := 3) (by norm_num) (S + H + 1); omega⟩

/-- least `r` with `S < r^3 + H` (so `r - 1` is the largest `p` with `p^3 + H ≤ S`). -/
noncomputable def rr (S H : ℕ) : ℕ := Nat.find (ex_r S H)
/-- least `q` with `S + H < q^3`. -/
noncomputable def qq (S H : ℕ) : ℕ := Nat.find (ex_q S H)

theorem rr_spec (S H : ℕ) : S < rr S H ^ 3 + H := Nat.find_spec (ex_r S H)
theorem qq_spec (S H : ℕ) : S + H < qq S H ^ 3 := Nat.find_spec (ex_q S H)

theorem rr_pred (S H : ℕ) {p : ℕ} (hp : p < rr S H) : p ^ 3 + H ≤ S := by
  have := Nat.find_min (ex_r S H) hp
  omega

theorem qq_min (S H : ℕ) {l : ℕ} (hl : l < qq S H) : l ^ 3 ≤ S + H := by
  have := Nat.find_min (ex_q S H) hl
  omega

theorem qq_le (S H : ℕ) {x : ℕ} (hx : S + H < x ^ 3) : qq S H ≤ x := Nat.find_min' (ex_q S H) hx

theorem rr_pos (S H : ℕ) (hHS : H ≤ S) : 1 ≤ rr S H := by
  by_contra h
  have h0 : rr S H = 0 := by omega
  have := rr_spec S H
  rw [h0] at this
  simp at this
  omega

/-- Fibre count: `2H ≤ 108 R² (qq − rr + 1)` whenever `qq ≤ 6R` and `H ≤ S`. -/
theorem fibre_count (S H R : ℕ) (hHS : H ≤ S) (hq : qq S H ≤ 6 * R) :
    2 * H ≤ 108 * R ^ 2 * (qq S H - rr S H + 1) := by
  have hr1 := rr_pos S H hHS
  have hp := rr_pred S H (p := rr S H - 1) (by omega)
  have hqs := qq_spec S H
  have hspan : (rr S H - 1) ^ 3 + 2 * H ≤ qq S H ^ 3 := by omega
  have hpq : rr S H - 1 ≤ qq S H := by
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_left h.le 3
    omega
  exact cube_span hq hpq hspan (by omega)


/-! ### Rectangular dyadic shells -/

open Finset

/-- pairs `(i,k)` with `2R < i ≤ 3R`, `R < k ≤ 2R`, `R = 2^j m`. -/
def rect (m j : ℕ) : Finset (ℕ × ℕ) :=
  Ioc (2 * (2 ^ j * m)) (3 * (2 ^ j * m)) ×ˢ Ioc (2 ^ j * m) (2 * (2 ^ j * m))

/-- admissible `l` for the pair `(i,k)`: `rr ≤ l < qq`. -/
noncomputable def fib (m i k : ℕ) : Finset ℕ := Ico (rr (i ^ 3 + k ^ 3) (m ^ 3)) (qq (i ^ 3 + k ^ 3) (m ^ 3))

/-- all shells `j < J`. -/
noncomputable def Sig (m J : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ) :=
  (range J).sigma (fun j => (rect m j).sigma (fun p => fib m p.1 p.2))

theorem card_rect (m j : ℕ) : (rect m j).card = (2 ^ j * m) * (2 ^ j * m) := by
  unfold rect
  rw [card_product, Nat.card_Ioc, Nat.card_Ioc]
  congr 1 <;> omega

/-- membership facts for a triple in shell `j`. -/
theorem mem_props {m j i k l : ℕ} (hp : (i, k) ∈ rect m j) (hl : l ∈ fib m i k) :
    2 * (2 ^ j * m) < i ∧ i ≤ 3 * (2 ^ j * m) ∧ 2 ^ j * m < k ∧ k ≤ 2 * (2 ^ j * m) ∧
    m < k ∧ k ≤ i ∧ i < l ∧ l < 2 * i ∧
    i ^ 3 + k ^ 3 ≤ l ^ 3 + m ^ 3 ∧ l ^ 3 ≤ i ^ 3 + k ^ 3 + m ^ 3 := by
  unfold rect at hp
  unfold fib at hl
  simp only [mem_product, mem_Ioc] at hp
  rw [mem_Ico] at hl
  obtain ⟨⟨hi1, hi2⟩, hk1, hk2⟩ := hp
  obtain ⟨hl1, hl2⟩ := hl
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hmR : m ≤ 2 ^ j * m := Nat.le_mul_of_pos_left m (by omega)
  have hmk : m < k := by omega
  have hki : k ≤ i := by omega
  have hmk3 : m ^ 3 < k ^ 3 := Nat.pow_lt_pow_left hmk (by norm_num)
  have hki3 : k ^ 3 ≤ i ^ 3 := Nat.pow_le_pow_left hki 3
  have hrl : rr (i ^ 3 + k ^ 3) (m ^ 3) ^ 3 ≤ l ^ 3 := Nat.pow_le_pow_left hl1 3
  have hrs := rr_spec (i ^ 3 + k ^ 3) (m ^ 3)
  have hlo : i ^ 3 + k ^ 3 ≤ l ^ 3 + m ^ 3 := by omega
  have hhi := qq_min (i ^ 3 + k ^ 3) (m ^ 3) hl2
  have hil : i < l := by
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_left h 3
    omega
  have h8 : (2 * i) ^ 3 = 8 * i ^ 3 := by ring
  have hq2 : qq (i ^ 3 + k ^ 3) (m ^ 3) ≤ 2 * i := qq_le _ _ (by rw [h8]; omega)
  exact ⟨hi1, hi2, hk1, hk2, hmk, hki, hil, by omega, hlo, hhi⟩

/-- per-shell yield: `H ≤ 54 (T_j + R²)`. -/
theorem shell_yield (m j : ℕ) (hm : 1 ≤ m) :
    m ^ 3 ≤ 54 * (∑ p ∈ rect m j, (fib m p.1 p.2).card + (2 ^ j * m) ^ 2) := by
  set R := 2 ^ j * m with hR
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hRpos : 0 < R := by positivity
  have hpt : ∀ p ∈ rect m j, 2 * m ^ 3 ≤ 108 * R ^ 2 * ((fib m p.1 p.2).card + 1) := by
    rintro ⟨i, k⟩ hp
    unfold rect at hp
    simp only [mem_product, mem_Ioc] at hp
    obtain ⟨⟨hi1, hi2⟩, hk1, hk2⟩ := hp
    have hmR : m ≤ R := Nat.le_mul_of_pos_left m (by omega)
    have hmk3 : m ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hki3 : k ^ 3 ≤ i ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hmi3 : m ^ 3 < i ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have h8 : (2 * i) ^ 3 = 8 * i ^ 3 := by ring
    have hq2 : qq (i ^ 3 + k ^ 3) (m ^ 3) ≤ 2 * i := qq_le _ _ (by rw [h8]; omega)
    have hfc := fibre_count (i ^ 3 + k ^ 3) (m ^ 3) R (by omega) (by omega)
    unfold fib
    rw [Nat.card_Ico]
    exact hfc
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, card_rect, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, card_rect, smul_eq_mul] at hsum
  -- hsum : R*R*(2 m^3) ≤ 108 R^2 (T + R*R*1)
  have h2 : R ^ 2 * (2 * m ^ 3) ≤ R ^ 2 * (108 * (∑ p ∈ rect m j, (fib m p.1 p.2).card + R ^ 2)) := by
    have e1 : R * R * (2 * m ^ 3) = R ^ 2 * (2 * m ^ 3) := by ring
    have e2 : 108 * R ^ 2 * (∑ p ∈ rect m j, (fib m p.1 p.2).card + R * R * 1)
        = R ^ 2 * (108 * (∑ p ∈ rect m j, (fib m p.1 p.2).card + R ^ 2)) := by ring
    rw [e1, e2] at hsum
    exact hsum
  have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  omega

theorem card_Sig (m J : ℕ) :
    (Sig m J).card = ∑ j ∈ range J, ∑ p ∈ rect m j, (fib m p.1 p.2).card := by
  unfold Sig
  rw [card_sigma]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [card_sigma]

theorem sq_geom (m J : ℕ) : 3 * ∑ j ∈ range J, (2 ^ j * m) ^ 2 + m ^ 2 = (2 ^ J * m) ^ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have : (2 ^ (J + 1) * m) ^ 2 = 4 * (2 ^ J * m) ^ 2 := by ring
    rw [this]; linarith

/-- total yield over `J` shells. -/
theorem total_yield (m J : ℕ) (hm : 1 ≤ m) :
    J * m ^ 3 ≤ 54 * ((Sig m J).card + ∑ j ∈ range J, (2 ^ j * m) ^ 2) := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ range J) => shell_yield m j hm)
  rw [Finset.sum_const, card_range, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [card_Sig]
  exact h


/-! ### B₃ signed injectivity -/

/-- Verbatim copy of `Erdos41.NtupleCondition` from formal-conjecture.lean. -/
def NtupleCondition {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) → (∀ j ∈ J, j ∈ A) → I.card = n → J.card = n → I.sum = J.sum → I = J

theorem signed_output_inj {A : Set ℕ} (hA : NtupleCondition A 3) {u v w u' v' w' : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hu' : u' ∈ A) (hv' : v' ∈ A) (hw' : w' ∈ A)
    (hwu : w ≠ u) (hwv : w ≠ v)
    (h : (u : ℤ) + v - w = (u' : ℤ) + v' - w') :
    w = w' ∧ (u ::ₘ v ::ₘ 0 : Multiset ℕ) = u' ::ₘ v' ::ₘ 0 := by
  have hm := hA (u ::ₘ v ::ₘ w' ::ₘ 0) (u' ::ₘ v' ::ₘ w ::ₘ 0)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> assumption)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> assumption)
    (by simp) (by simp) (by simp; omega)
  have hwmem : w ∈ (u ::ₘ v ::ₘ w' ::ₘ 0 : Multiset ℕ) := by rw [hm]; simp
  simp at hwmem
  have hww : w = w' := by
    rcases hwmem with h1 | h1 | h1
    · exact absurd h1 hwu
    · exact absurd h1 hwv
    · exact h1
  subst hww
  refine ⟨rfl, ?_⟩
  have e1 : (u ::ₘ v ::ₘ w ::ₘ 0 : Multiset ℕ) = w ::ₘ u ::ₘ v ::ₘ 0 := by
    rw [Multiset.cons_swap v w, Multiset.cons_swap u w]
  have e2 : (u' ::ₘ v' ::ₘ w ::ₘ 0 : Multiset ℕ) = w ::ₘ u' ::ₘ v' ::ₘ 0 := by
    rw [Multiset.cons_swap v' w, Multiset.cons_swap u' w]
  rw [e1, e2] at hm
  exact (Multiset.cons_inj_right w).mp hm

theorem signed_output_inj_ordered {A : Set ℕ} (hA : NtupleCondition A 3) {u v w u' v' w' : ℕ}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hu' : u' ∈ A) (hv' : v' ∈ A) (hw' : w' ∈ A)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≤ v) (huv' : u' ≤ v')
    (h : (u : ℤ) + v - w = (u' : ℤ) + v' - w') :
    u = u' ∧ v = v' ∧ w = w' := by
  obtain ⟨hww, hm⟩ := signed_output_inj hA hu hv hw hu' hv' hw' hwu hwv h
  have m1 : u ∈ (u' ::ₘ v' ::ₘ 0 : Multiset ℕ) := by rw [← hm]; simp
  have m2 : v ∈ (u' ::ₘ v' ::ₘ 0 : Multiset ℕ) := by rw [← hm]; simp
  have m3 : u' ∈ (u ::ₘ v ::ₘ 0 : Multiset ℕ) := by rw [hm]; simp
  have m4 : v' ∈ (u ::ₘ v ::ₘ 0 : Multiset ℕ) := by rw [hm]; simp
  simp at m1 m2 m3 m4
  refine ⟨?_, ?_, hww⟩ <;> omega

/-! ### Triple set, injectivity of the coordinate map, packing and deletion -/

/-- coordinate map `⟨j,(i,k),l⟩ ↦ (i,k,l)`. -/
def coord (x : Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ) : ℕ × ℕ × ℕ := (x.2.1.1, x.2.1.2, x.2.2)

theorem shell_unique {m j j' i : ℕ} (h1 : 2 * (2 ^ j * m) < i) (h2 : i ≤ 3 * (2 ^ j * m))
    (h1' : 2 * (2 ^ j' * m) < i) (h2' : i ≤ 3 * (2 ^ j' * m)) : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hp : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by norm_num) h
    have hp2 : 2 ^ (j + 1) * m ≤ 2 ^ j' * m := Nat.mul_le_mul_right m hp
    rw [pow_succ] at hp2
    have : 2 ^ j * 2 * m = 2 * (2 ^ j * m) := by ring
    omega
  · have hp : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
    have hp2 : 2 ^ (j' + 1) * m ≤ 2 ^ j * m := Nat.mul_le_mul_right m hp
    rw [pow_succ] at hp2
    have : 2 ^ j' * 2 * m = 2 * (2 ^ j' * m) := by ring
    omega

theorem coord_injOn (m J : ℕ) : Set.InjOn coord (Sig m J : Set _) := by
  rintro ⟨j, ⟨i, k⟩, l⟩ hx ⟨j', ⟨i', k'⟩, l'⟩ hy heq
  simp only [coord, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rw [mem_coe] at hx hy
  simp only [Sig, mem_sigma, mem_range] at hx hy
  obtain ⟨_, hpx, _⟩ := hx
  obtain ⟨_, hpy, _⟩ := hy
  unfold rect at hpx hpy
  simp only [mem_product, mem_Ioc] at hpx hpy
  have := shell_unique hpx.1.1 hpx.1.2 hpy.1.1 hpy.1.2
  subst this
  rfl

theorem coord_props {m J : ℕ} {x : Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ} (hx : x ∈ Sig m J) :
    ∃ j, j < J ∧ 2 * (2 ^ j * m) < x.2.1.1 ∧ x.2.1.1 ≤ 3 * (2 ^ j * m) ∧
    2 ^ j * m < x.2.1.2 ∧ x.2.1.2 ≤ 2 * (2 ^ j * m) ∧
    m < x.2.1.2 ∧ x.2.1.2 ≤ x.2.1.1 ∧ x.2.1.1 < x.2.2 ∧ x.2.2 < 2 * x.2.1.1 ∧
    x.2.1.1 ^ 3 + x.2.1.2 ^ 3 ≤ x.2.2 ^ 3 + m ^ 3 ∧
    x.2.2 ^ 3 ≤ x.2.1.1 ^ 3 + x.2.1.2 ^ 3 + m ^ 3 := by
  obtain ⟨j, ⟨i, k⟩, l⟩ := x
  simp only [Sig, mem_sigma, mem_range] at hx
  obtain ⟨hj, hp, hl⟩ := hx
  exact ⟨j, hj, mem_props hp hl⟩

theorem val_bound (a : ℕ → ℕ) (C : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hcC : c ≤ C) {m i k l : ℕ}
    (hlo : i ^ 3 + k ^ 3 ≤ l ^ 3 + m ^ 3) (hhi : l ^ 3 ≤ i ^ 3 + k ^ 3 + m ^ 3)
    (gi : |(a i : ℝ) - c * (i : ℝ) ^ 3| ≤ (m : ℝ) ^ 3)
    (gk : |(a k : ℝ) - c * (k : ℝ) ^ 3| ≤ (m : ℝ) ^ 3)
    (gl : |(a l : ℝ) - c * (l : ℝ) ^ 3| ≤ (m : ℝ) ^ 3) :
    ((a k : ℤ) + a i - a l) ∈ Icc (-((((C + 3) * m ^ 3 : ℕ)) : ℤ)) ((((C + 3) * m ^ 3 : ℕ)) : ℤ) := by
  have e1 := abs_le.mp gi
  have e2 := abs_le.mp gk
  have e3 := abs_le.mp gl
  have hlo' : (i : ℝ) ^ 3 + (k : ℝ) ^ 3 ≤ (l : ℝ) ^ 3 + (m : ℝ) ^ 3 := by exact_mod_cast hlo
  have hhi' : (l : ℝ) ^ 3 ≤ (i : ℝ) ^ 3 + (k : ℝ) ^ 3 + (m : ℝ) ^ 3 := by exact_mod_cast hhi
  have hH : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hd1 : c * ((i : ℝ) ^ 3 + (k : ℝ) ^ 3 - (l : ℝ) ^ 3) ≤ (C : ℝ) * (m : ℝ) ^ 3 := by
    have : c * ((i : ℝ) ^ 3 + (k : ℝ) ^ 3 - (l : ℝ) ^ 3) ≤ c * (m : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    nlinarith
  have hd2 : -((C : ℝ) * (m : ℝ) ^ 3) ≤ c * ((i : ℝ) ^ 3 + (k : ℝ) ^ 3 - (l : ℝ) ^ 3) := by
    have : c * (-(m : ℝ) ^ 3) ≤ c * ((i : ℝ) ^ 3 + (k : ℝ) ^ 3 - (l : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    nlinarith
  have key : (((a k : ℤ) + a i - a l : ℤ) : ℝ)
      = c * ((i : ℝ) ^ 3 + (k : ℝ) ^ 3 - (l : ℝ) ^ 3) + ((a k : ℝ) - c * (k : ℝ) ^ 3)
        + ((a i : ℝ) - c * (i : ℝ) ^ 3) - ((a l : ℝ) - c * (l : ℝ) ^ 3) := by push_cast; ring
  have hMr : (((((C + 3) * m ^ 3 : ℕ)) : ℤ) : ℝ) = ((C : ℝ) + 3) * (m : ℝ) ^ 3 := by push_cast; ring
  rw [mem_Icc]
  constructor
  · have : ((-((((C + 3) * m ^ 3 : ℕ)) : ℤ) : ℤ) : ℝ) ≤ (((a k : ℤ) + a i - a l : ℤ) : ℝ) := by
      rw [key, Int.cast_neg, hMr]; linarith
    exact_mod_cast this
  · have : (((a k : ℤ) + a i - a l : ℤ) : ℝ) ≤ (((((C + 3) * m ^ 3 : ℕ)) : ℤ) : ℝ) := by
      rw [key, hMr]; linarith
    exact_mod_cast this

theorem val_inj (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
    {i k l i' k' l' : ℕ} (hki : k ≤ i) (hil : i < l) (hki' : k' ≤ i') (hil' : i' < l')
    (heq : (a k : ℤ) + a i - a l = (a k' : ℤ) + a i' - a l') :
    i = i' ∧ k = k' ∧ l = l' := by
  have r := signed_output_inj_ordered hA (Set.mem_range_self k) (Set.mem_range_self i)
    (Set.mem_range_self l) (Set.mem_range_self k') (Set.mem_range_self i')
    (Set.mem_range_self l') (ha.injective.ne (by omega)) (ha.injective.ne (by omega))
    (ha.monotone hki) (ha.monotone hki') heq
  obtain ⟨r1, r2, r3⟩ := r
  exact ⟨ha.injective r2, ha.injective r1, ha.injective r3⟩

/-- the explicit deletion-and-packing ledger. -/
theorem good_le (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
    (C : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hcC : c ≤ C) (m J : ℕ) (hm : 1 ≤ m) :
    let n := 4 * 2 ^ J * m
    let Bad := (Icc 1 n).filter (fun t => ((m : ℝ) ^ 3) < |(a t : ℝ) - c * (t : ℝ) ^ 3|)
    (Sig m J).card ≤ (2 * ((C + 3) * m ^ 3) + 1) + 3 * (Bad.card * (n * n)) := by
  intro n Bad
  classical
  set I := Icc 1 n with hI
  set T := (Sig m J).image coord with hT
  have hcardT : T.card = (Sig m J).card := card_image_of_injOn (coord_injOn m J)
  -- every triple lies in I³ with canonical ordering
  have hTprops : ∀ y ∈ T, ∃ j, j < J ∧ 2 * (2 ^ j * m) < y.1 ∧ y.1 ≤ 3 * (2 ^ j * m) ∧
      2 ^ j * m < y.2.1 ∧ y.2.1 ≤ 2 * (2 ^ j * m) ∧
      m < y.2.1 ∧ y.2.1 ≤ y.1 ∧ y.1 < y.2.2 ∧ y.2.2 < 2 * y.1 ∧
      y.1 ^ 3 + y.2.1 ^ 3 ≤ y.2.2 ^ 3 + m ^ 3 ∧ y.2.2 ^ 3 ≤ y.1 ^ 3 + y.2.1 ^ 3 + m ^ 3 := by
    intro y hy
    rw [hT, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact coord_props hx
  have hTI : ∀ y ∈ T, y.1 ∈ I ∧ y.2.1 ∈ I ∧ y.2.2 ∈ I := by
    intro y hy
    obtain ⟨j, hj, h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hTprops y hy
    have hp : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
    have hp2 : 2 ^ (j + 1) * m ≤ 2 ^ J * m := Nat.mul_le_mul_right m hp
    rw [pow_succ] at hp2
    have e1 : 2 ^ j * 2 * m = 2 * (2 ^ j * m) := by ring
    have e2 : 4 * 2 ^ J * m = 4 * (2 ^ J * m) := by ring
    simp only [hI, mem_Icc, n, e2]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  set G := T.filter (fun y => y.1 ∉ Bad ∧ y.2.1 ∉ Bad ∧ y.2.2 ∉ Bad) with hG
  have hsub : T ⊆ G ∪ (Bad ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (Bad ×ˢ I)) ∪ (I ×ˢ (I ×ˢ Bad)) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hTI y hy
    by_cases g1 : y.1 ∈ Bad
    · simp [mem_union, mem_product, g1, h2, h3]
    by_cases g2 : y.2.1 ∈ Bad
    · simp [mem_union, mem_product, g2, h1, h3]
    by_cases g3 : y.2.2 ∈ Bad
    · simp [mem_union, mem_product, g3, h1, h2]
    simp [hG, mem_union, mem_filter, hy, g1, g2, g3]
  have hcard1 : T.card ≤ G.card + Bad.card * (n * n) + n * (Bad.card * n) + n * (n * Bad.card) := by
    have := card_le_card hsub
    refine le_trans this (le_trans (card_union_le _ _) ?_)
    have u1 := card_union_le (G ∪ (Bad ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (Bad ×ˢ I))) (I ×ˢ (I ×ˢ Bad))
    have u2 := card_union_le (G ∪ (Bad ×ˢ (I ×ˢ I))) (I ×ˢ (Bad ×ˢ I))
    have u3 := card_union_le G (Bad ×ˢ (I ×ˢ I))
    have cI : I.card = n := by rw [hI, Nat.card_Icc]; omega
    simp only [card_product, cI] at u1 u2 u3 ⊢
    omega
  -- packing of good triples into an integer interval
  have gb : ∀ t ∈ I, t ∉ Bad → |(a t : ℝ) - c * (t : ℝ) ^ 3| ≤ (m : ℝ) ^ 3 := by
    intro t ht htb
    by_contra hcon
    push Not at hcon
    exact htb (mem_filter.mpr ⟨ht, hcon⟩)
  have hval : ∀ y ∈ G, ((a y.2.1 : ℤ) + a y.1 - a y.2.2) ∈
      Icc (-((((C + 3) * m ^ 3 : ℕ)) : ℤ)) ((((C + 3) * m ^ 3 : ℕ)) : ℤ) := by
    intro y hy
    rw [hG, mem_filter] at hy
    obtain ⟨hyT, g1, g2, g3⟩ := hy
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hlo, hhi⟩ := hTprops y hyT
    obtain ⟨h1, h2, h3⟩ := hTI y hyT
    exact val_bound a C c hc0 hcC hlo hhi (gb _ h1 g1) (gb _ h2 g2) (gb _ h3 g3)
  have hinj : Set.InjOn (fun y : ℕ × ℕ × ℕ => ((a y.2.1 : ℤ) + a y.1 - a y.2.2)) (G : Set _) := by
    rintro ⟨i, k, l⟩ hy ⟨i', k', l'⟩ hy' heq
    have hyT : (i, k, l) ∈ T := (mem_filter.mp (mem_coe.mp hy)).1
    have hyT' : (i', k', l') ∈ T := (mem_filter.mp (mem_coe.mp hy')).1
    obtain ⟨_, _, _, _, _, _, _, hki, hil, _, _, _⟩ := hTprops _ hyT
    obtain ⟨_, _, _, _, _, _, _, hki', hil', _, _, _⟩ := hTprops _ hyT'
    obtain ⟨r1, r2, r3⟩ := val_inj a ha hA hki hil hki' hil' heq
    subst r1; subst r2; subst r3
    rfl
  have hGcard : G.card ≤ 2 * ((C + 3) * m ^ 3) + 1 := by
    have h1 := card_le_card_of_injOn _ (fun y hy => hval y hy) hinj
    rw [Int.card_Icc] at h1
    omega
  rw [← hcardT]
  have : n * (Bad.card * n) = Bad.card * (n * n) := by ring
  have : n * (n * Bad.card) = Bad.card * (n * n) := by ring
  omega


/-! ### Main theorem: universal bounded-cubic-profile exclusion -/

/-- **Dyadic profile exclusion.** For every B₃ sequence `a`, every natural `C`, every real
`c ∈ [0,C]`, every `J ≥ 108(C+3)+1` and every `m ≥ 36·4^J`, the number `B` of ranks
`t ∈ [1, n]`, `n = 4·2^J·m`, with `|a t − c t³| > m³` satisfies `m ≤ 10368·4^J·B`,
i.e. `B ≥ n / (41472·8^J)`. -/
theorem profile_exclusion (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
    (C : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hcC : c ≤ C) (m J : ℕ)
    (hJ : 108 * (C + 3) + 1 ≤ J) (hm : 36 * 4 ^ J ≤ m) :
    m ≤ 10368 * 4 ^ J *
      ((Icc 1 (4 * 2 ^ J * m)).filter
        (fun t => ((m : ℝ) ^ 3) < |(a t : ℝ) - c * (t : ℝ) ^ 3|)).card := by
  set B := ((Icc 1 (4 * 2 ^ J * m)).filter
        (fun t => ((m : ℝ) ^ 3) < |(a t : ℝ) - c * (t : ℝ) ^ 3|)).card with hB
  have hX : (1 : ℕ) ≤ 4 ^ J := Nat.one_le_pow _ _ (by norm_num)
  have hm1 : 1 ≤ m := by omega
  have hY := total_yield m J hm1
  have hG := good_le a ha hA C c hc0 hcC m J hm1
  simp only at hG
  rw [← hB] at hG
  have hgeo := sq_geom m J
  have h4 : (2 ^ J * m) ^ 2 = 4 ^ J * m ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm J 2, pow_mul]; norm_num
  rw [h4] at hgeo
  have hnn : 4 * 2 ^ J * m * (4 * 2 ^ J * m) = 16 * (4 ^ J * m ^ 2) := by
    have : (4 * 2 ^ J * m) * (4 * 2 ^ J * m) = 16 * (2 ^ J * m) ^ 2 := by ring
    rw [this, h4]
  rw [hnn] at hG
  have h1 : (108 * (C + 3) + 1) * m ^ 3 ≤ J * m ^ 3 := Nat.mul_le_mul_right _ hJ
  have h5 : 36 * 4 ^ J * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm
  have hm3 : m ^ 3 = m * m ^ 2 := by ring
  have h6 : 36 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
  set W := 4 ^ J * m ^ 2 with hW
  set S := ∑ j ∈ range J, (2 ^ j * m) ^ 2
  set T := (Sig m J).card
  have hBW : B * (16 * W) = 16 * (B * W) := by ring
  rw [hBW] at hG
  have h5' : 36 * W ≤ m ^ 3 := by rw [hW, hm3]; linarith
  have key : m ^ 3 ≤ 10368 * (B * W) := by nlinarith
  have key2 : m * m ^ 2 ≤ (10368 * 4 ^ J * B) * m ^ 2 := by
    have : (10368 * 4 ^ J * B) * m ^ 2 = 10368 * (B * W) := by rw [hW]; ring
    rw [this, ← hm3]; exact key
  exact Nat.le_of_mul_le_mul_right key2 (by positivity)


/-! ### Corollary: no B₃ sequence converges to a cubic profile in density -/

/-- Density-cubic hypothesis: for every `ε > 0` the ranks with `|a t − c t³| > ε t³` have
density zero (stated without division as `D · #bad ≤ N` eventually, for every `D`).
Ordinary convergence `a t / t³ → c` implies it. -/
def DensityCubic (a : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℕ, 0 < D → ∃ N0 : ℕ, ∀ N, N0 ≤ N →
    D * ((Icc 1 N).filter (fun t : ℕ => ε * (t : ℝ) ^ 3 < |(a t : ℝ) - c * (t : ℝ) ^ 3|)).card ≤ N

theorem no_density_cubic (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
    (c : ℝ) (hd : DensityCubic a c) : False := by
  classical
  by_cases hc : c < 0
  · obtain ⟨N0, hN0⟩ := hd (-c / 2) (by linarith) 2 (by norm_num)
    have h := hN0 (N0 + 1) (by omega)
    have hall : (Icc 1 (N0 + 1)).filter
        (fun t : ℕ => -c / 2 * (t : ℝ) ^ 3 < |(a t : ℝ) - c * (t : ℝ) ^ 3|) = Icc 1 (N0 + 1) := by
      apply filter_true_of_mem
      intro t ht
      rw [mem_Icc] at ht
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht.1
      have ht3 : (0 : ℝ) < (t : ℝ) ^ 3 := by positivity
      have hat : (0 : ℝ) ≤ a t := by positivity
      have : -c / 2 * (t : ℝ) ^ 3 < (a t : ℝ) - c * (t : ℝ) ^ 3 := by nlinarith
      exact lt_of_lt_of_le this (le_abs_self _)
    rw [hall, Nat.card_Icc] at h
    omega
  push Not at hc
  obtain ⟨C, hC⟩ := exists_nat_ge c
  obtain ⟨J, hJ⟩ : ∃ J, J = 108 * (C + 3) + 1 := ⟨_, rfl⟩
  have h8 : (0 : ℝ) < 64 * 8 ^ J := by positivity
  obtain ⟨N0, hN0⟩ := hd (1 / (64 * 8 ^ J)) (by positivity) (82944 * 8 ^ J) (by positivity)
  set m := 36 * 4 ^ J + N0 with hm
  have hX : 1 ≤ 4 ^ J := Nat.one_le_pow _ _ (by norm_num)
  have hY : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  set n := 4 * 2 ^ J * m with hn
  have hmn : m ≤ n := by
    have : 1 * m ≤ (4 * 2 ^ J) * m := Nat.mul_le_mul_right m (by omega)
    rw [hn]; linarith
  have hmain := profile_exclusion a ha hA C c hc hC m J (le_of_eq hJ.symm) (by omega)
  have hden := hN0 n (by omega)
  -- the profile-bad set is contained in the ε-bad set
  have hsub : (Icc 1 n).filter (fun t : ℕ => ((m : ℝ) ^ 3) < |(a t : ℝ) - c * (t : ℝ) ^ 3|) ⊆
      (Icc 1 n).filter (fun t : ℕ => 1 / (64 * 8 ^ J) * (t : ℝ) ^ 3 < |(a t : ℝ) - c * (t : ℝ) ^ 3|) := by
    intro t ht
    rw [mem_filter] at ht ⊢
    refine ⟨ht.1, lt_of_le_of_lt ?_ ht.2⟩
    have htn : (t : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp ht.1).2
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have hp : (t : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ ht0 htn 3
    have hn3 : (n : ℝ) ^ 3 = 64 * 8 ^ J * (m : ℝ) ^ 3 := by
      rw [hn]; push_cast
      have : ((2 : ℝ) ^ J) ^ 3 = 8 ^ J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (4 * 2 ^ J * (m : ℝ)) ^ 3 = 64 * ((2 : ℝ) ^ J) ^ 3 * (m : ℝ) ^ 3 := by ring
        _ = 64 * 8 ^ J * (m : ℝ) ^ 3 := by rw [this]
    calc 1 / (64 * 8 ^ J) * (t : ℝ) ^ 3 ≤ 1 / (64 * 8 ^ J) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (m : ℝ) ^ 3 := by rw [hn3]; field_simp
  have hcard := card_le_card hsub
  rw [← hn] at hmain
  generalize ((Icc 1 n).filter
    (fun t : ℕ => ((m : ℝ) ^ 3) < |(a t : ℝ) - c * (t : ℝ) ^ 3|)).card = B at hmain hcard
  generalize ((Icc 1 n).filter
    (fun t : ℕ => 1 / (64 * 8 ^ J) * (t : ℝ) ^ 3 < |(a t : ℝ) - c * (t : ℝ) ^ 3|)).card = B' at hcard hden
  have h84 : 2 ^ J * 4 ^ J = 8 ^ J := by rw [← mul_pow]; norm_num
  have e1 : n ≤ 41472 * (8 ^ J * B) := by
    calc n = 4 * 2 ^ J * m := hn
      _ ≤ 4 * 2 ^ J * (10368 * 4 ^ J * B) := Nat.mul_le_mul_left _ hmain
      _ = 41472 * ((2 ^ J * 4 ^ J) * B) := by ring
      _ = 41472 * (8 ^ J * B) := by rw [h84]
  have e3 : 8 ^ J * B ≤ 8 ^ J * B' := Nat.mul_le_mul_left _ hcard
  have e4 : 82944 * 8 ^ J * B' = 82944 * (8 ^ J * B') := by ring
  rw [e4] at hden
  have hm1 : 1 ≤ m := by omega
  have hnpos : 1 ≤ n := by omega
  omega


/-! ### Shell-dependent coefficients (multiscale incompatibility) -/

/-- local bad ranks of shell `j` for coefficient `c j`, inside the enlarged interval `(R, 6R]`. -/
noncomputable def LBad (a : ℕ → ℕ) (c : ℕ → ℝ) (m j : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (2 ^ j * m) (6 * (2 ^ j * m))).filter
    (fun t : ℕ => ((m : ℝ) ^ 3) < |(a t : ℝ) - c j * (t : ℝ) ^ 3|)

theorem good_le_local (a : ℕ → ℕ) (ha : StrictMono a) (hA : NtupleCondition (Set.range a) 3)
    (C : ℕ) (c : ℕ → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hcC : ∀ j, c j ≤ C) (m J : ℕ) :
    (Sig m J).card ≤ (2 * ((C + 3) * m ^ 3) + 1) +
      3 * ((∑ j ∈ range J, (LBad a c m j).card) * ((4 * 2 ^ J * m) * (4 * 2 ^ J * m))) := by
  classical
  set n := 4 * 2 ^ J * m with hn
  set I := Icc 1 n with hI
  set T := (Sig m J).image coord with hT
  have hcardT : T.card = (Sig m J).card := card_image_of_injOn (coord_injOn m J)
  have hTprops : ∀ y ∈ T, ∃ j, j < J ∧ 2 * (2 ^ j * m) < y.1 ∧ y.1 ≤ 3 * (2 ^ j * m) ∧
      2 ^ j * m < y.2.1 ∧ y.2.1 ≤ 2 * (2 ^ j * m) ∧
      m < y.2.1 ∧ y.2.1 ≤ y.1 ∧ y.1 < y.2.2 ∧ y.2.2 < 2 * y.1 ∧
      y.1 ^ 3 + y.2.1 ^ 3 ≤ y.2.2 ^ 3 + m ^ 3 ∧ y.2.2 ^ 3 ≤ y.1 ^ 3 + y.2.1 ^ 3 + m ^ 3 := by
    intro y hy
    rw [hT, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact coord_props hx
  have hTI : ∀ y ∈ T, y.1 ∈ I ∧ y.2.1 ∈ I ∧ y.2.2 ∈ I := by
    intro y hy
    obtain ⟨j, hj, h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hTprops y hy
    have hp : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
    have hp2 : 2 ^ (j + 1) * m ≤ 2 ^ J * m := Nat.mul_le_mul_right m hp
    rw [pow_succ] at hp2
    have e1 : 2 ^ j * 2 * m = 2 * (2 ^ j * m) := by ring
    have e2 : 4 * 2 ^ J * m = 4 * (2 ^ J * m) := by ring
    simp only [hI, mem_Icc, hn, e2]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  set L := fun j => LBad a c m j with hL
  set X := fun j => (L j ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (L j ×ˢ I)) ∪ (I ×ˢ (I ×ˢ L j)) with hX
  set G := T.filter (fun y => ∀ j ∈ range J, 2 * (2 ^ j * m) < y.1 → y.1 ≤ 3 * (2 ^ j * m) →
      (y.1 ∉ L j ∧ y.2.1 ∉ L j ∧ y.2.2 ∉ L j)) with hG
  have hsub : T ⊆ G ∪ (range J).biUnion X := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hTI y hy
    by_cases hg : ∀ j ∈ range J, 2 * (2 ^ j * m) < y.1 → y.1 ≤ 3 * (2 ^ j * m) →
        (y.1 ∉ L j ∧ y.2.1 ∉ L j ∧ y.2.2 ∉ L j)
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hg⟩)
    · push Not at hg
      obtain ⟨j, hj, _, _, hbad⟩ := hg
      apply mem_union_right
      rw [mem_biUnion]
      refine ⟨j, hj, ?_⟩
      by_cases g1 : y.1 ∈ L j
      · simp [hX, mem_union, mem_product, g1, h2, h3]
      by_cases g2 : y.2.1 ∈ L j
      · simp [hX, mem_union, mem_product, g2, h1, h3]
      have g3 : y.2.2 ∈ L j := hbad g1 g2
      simp [hX, mem_union, mem_product, g3, h1, h2]
  have cI : I.card = n := by rw [hI, Nat.card_Icc]; omega
  have hXc : ∀ j ∈ range J, (X j).card ≤ 3 * ((L j).card * (n * n)) := by
    intro j _
    have u1 := card_union_le ((L j ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (L j ×ˢ I))) (I ×ˢ (I ×ˢ L j))
    have u2 := card_union_le (L j ×ˢ (I ×ˢ I)) (I ×ˢ (L j ×ˢ I))
    simp only [card_product, cI] at u1 u2
    have e1 : n * ((L j).card * n) = (L j).card * (n * n) := by ring
    have e2 : n * (n * (L j).card) = (L j).card * (n * n) := by ring
    show (((L j ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (L j ×ˢ I))) ∪ (I ×ˢ (I ×ˢ L j))).card ≤ _
    omega
  have hU : ((range J).biUnion X).card ≤ 3 * ((∑ j ∈ range J, (L j).card) * (n * n)) := by
    refine le_trans (card_biUnion_le) ?_
    refine le_trans (Finset.sum_le_sum hXc) ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hcard1 : T.card ≤ G.card + 3 * ((∑ j ∈ range J, (L j).card) * (n * n)) :=
    le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (by omega))
  have hval : ∀ y ∈ G, ((a y.2.1 : ℤ) + a y.1 - a y.2.2) ∈
      Icc (-((((C + 3) * m ^ 3 : ℕ)) : ℤ)) ((((C + 3) * m ^ 3 : ℕ)) : ℤ) := by
    intro y hy
    rw [hG, mem_filter] at hy
    obtain ⟨hyT, hgood⟩ := hy
    obtain ⟨j, hj, hi1, hi2, hk1, hk2, _, _, hil, hl2, hlo, hhi⟩ := hTprops y hyT
    obtain ⟨g1, g2, g3⟩ := hgood j (mem_range.mpr hj) hi1 hi2
    have gb : ∀ t, 2 ^ j * m < t → t ≤ 6 * (2 ^ j * m) → t ∉ L j →
        |(a t : ℝ) - c j * (t : ℝ) ^ 3| ≤ (m : ℝ) ^ 3 := by
      intro t ht1 ht2 htb
      by_contra hcon
      push Not at hcon
      apply htb
      simp only [hL, LBad]
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht1, ht2⟩, hcon⟩
    exact val_bound a C (c j) (hc0 j) (hcC j) hlo hhi
      (gb _ (by omega) (by omega) g1) (gb _ hk1 (by omega) g2) (gb _ (by omega) (by omega) g3)
  have hinj : Set.InjOn (fun y : ℕ × ℕ × ℕ => ((a y.2.1 : ℤ) + a y.1 - a y.2.2)) (G : Set _) := by
    rintro ⟨i, k, l⟩ hy ⟨i', k', l'⟩ hy' heq
    have hyT : (i, k, l) ∈ T := (mem_filter.mp (mem_coe.mp hy)).1
    have hyT' : (i', k', l') ∈ T := (mem_filter.mp (mem_coe.mp hy')).1
    obtain ⟨_, _, _, _, _, _, _, hki, hil, _, _, _⟩ := hTprops _ hyT
    obtain ⟨_, _, _, _, _, _, _, hki', hil', _, _, _⟩ := hTprops _ hyT'
    obtain ⟨r1, r2, r3⟩ := val_inj a ha hA hki hil hki' hil' heq
    subst r1; subst r2; subst r3
    rfl
  have hGcard : G.card ≤ 2 * ((C + 3) * m ^ 3) + 1 := by
    have h1 := card_le_card_of_injOn _ (fun y hy => hval y hy) hinj
    rw [Int.card_Icc] at h1
    omega
  have hLL : (∑ j ∈ range J, (L j).card) = ∑ j ∈ range J, (LBad a c m j).card := rfl
  rw [hLL] at hcard1
  rw [← hcardT]
  omega

/-- **Multiscale profile exclusion.** Coefficients may drift between shells: for any
`c : ℕ → ℝ` with values in `[0,C]`, the local bad counts `Σ_{j<J} |LBad_j| ≥ m/(10368·4^J)`. -/
theorem profile_exclusion_local (a : ℕ → ℕ) (ha : StrictMono a)
    (hA : NtupleCondition (Set.range a) 3)
    (C : ℕ) (c : ℕ → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hcC : ∀ j, c j ≤ C) (m J : ℕ)
    (hJ : 108 * (C + 3) + 1 ≤ J) (hm : 36 * 4 ^ J ≤ m) :
    m ≤ 10368 * 4 ^ J * ∑ j ∈ range J, (LBad a c m j).card := by
  have hX : (1 : ℕ) ≤ 4 ^ J := Nat.one_le_pow _ _ (by norm_num)
  have hm1 : 1 ≤ m := by omega
  have hY := total_yield m J hm1
  have hG := good_le_local a ha hA C c hc0 hcC m J
  generalize (∑ j ∈ range J, (LBad a c m j).card) = B at hG ⊢
  have hgeo := sq_geom m J
  have h4 : (2 ^ J * m) ^ 2 = 4 ^ J * m ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm J 2, pow_mul]; norm_num
  rw [h4] at hgeo
  have hnn : 4 * 2 ^ J * m * (4 * 2 ^ J * m) = 16 * (4 ^ J * m ^ 2) := by
    have : (4 * 2 ^ J * m) * (4 * 2 ^ J * m) = 16 * (2 ^ J * m) ^ 2 := by ring
    rw [this, h4]
  rw [hnn] at hG
  have h1 : (108 * (C + 3) + 1) * m ^ 3 ≤ J * m ^ 3 := Nat.mul_le_mul_right _ hJ
  have h5 : 36 * 4 ^ J * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm
  have hm3 : m ^ 3 = m * m ^ 2 := by ring
  have h6 : 36 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
  set W := 4 ^ J * m ^ 2 with hW
  set S := ∑ j ∈ range J, (2 ^ j * m) ^ 2
  set T := (Sig m J).card
  have hBW : B * (16 * W) = 16 * (B * W) := by ring
  rw [hBW] at hG
  have h5' : 36 * W ≤ m ^ 3 := by rw [hW, hm3]; linarith
  have key : m ^ 3 ≤ 10368 * (B * W) := by nlinarith
  have key2 : m * m ^ 2 ≤ (10368 * 4 ^ J * B) * m ^ 2 := by
    have : (10368 * 4 ^ J * B) * m ^ 2 = 10368 * (B * W) := by rw [hW]; ring
    rw [this, ← hm3]; exact key
  exact Nat.le_of_mul_le_mul_right key2 (by positivity)

end Erdos41Dyadic
