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
# Erdős #41, iteration 9: `liminf < 1196/1000` from the combined forward + reverse ledger

Instance of `Erdos41Reverse.liminf_le_rev` with `d = 10^12`, `u = 1/12`, `λ = 1/168`.
* `LX`, `LY`: `96` blocks each, `(width, 10^12 × bound of the block mean of α)`; they certify
  `B d ≥ 173479/10^5`.
* `LZ`: `16` blocks; the reverse slope is constant on each rank rectangle,
  `φ = min(12, 1/(1 - ᾱ_p - ᾱ_q))` rounded down to `1/100`; it certifies
  `R₁ + R₂/2 ≥ 49179/10^4`.
All arithmetic is integer arithmetic checked by ordinary `decide`.
The forward ledger alone has the floating point limit `(3/lim B_d)^(1/3) ≈ 1.19986`; the reverse
forms are what brings the bound below it. PARTIAL result; it does not settle `erdos_41`.
-/

open Filter Set

namespace Erdos41RevTable

open Erdos41ZeroBridge Erdos41General Erdos41Reverse

/-! ## block data as lists -/

def LX : List (ℕ × ℕ) :=
  [(237782760, 4), (148268394, 33), (184791604, 114), (234607625, 336), (291276441, 881),
   (354262824, 2108), (423338918, 4671), (498575734, 9709), (579830451, 19105), (667520897,
   35864), (761187651, 64621), (860935013, 112309), (967187700, 189076), (1079165773, 309396),
   (1197370689, 493514), (1321972745, 769327), (1452553386, 1174581), (1589247210, 1759592),
   (1732590462, 2590763), (1881325796, 3754306), (2036501892, 5361020), (2198095549, 7552452),
   (2365366031, 10506856), (2538885973, 14447011), (2719112045, 19650279), (2905437015, 26458477),
   (3097168480, 35288023), (3295483423, 46645278), (3499862712, 61142887), (3709638615, 79513619),
   (3927393113, 102637948), (4150717281, 131564090), (4378423517, 167517846), (4614058273,
   211950334), (4856784913, 266578583), (5102794134, 333380701), (5355874642, 414652083),
   (5615761450, 513077841), (5882120560, 631757118), (6154540947, 774250766), (6432525827,
   944631080), (6715483194, 1147532745), (7002715623, 1388203858), (7304279306, 1672789895),
   (7605039717, 2008175131), (7907879272, 2401835259), (8230639712, 2862732329), (8541092133,
   3400535092), (8875758937, 4026251588), (9202105671, 4752329961), (9535396636, 5591954713),
   (9888217851, 6561085963), (10231180862, 7676706193), (10580943002, 8956863181), (10937280534,
   10422424381), (11311124593, 12097362037), (11677937715, 14007209259), (12049858695,
   16178954903), (12426623208, 18643166565), (12807683178, 21433278404), (13192411420,
   24585730651), (13580097206, 28140113865), (13969943571, 32139297015), (14361067183,
   36629534538), (14764346429, 41662712769), (15165507578, 47294656433), (15559454988,
   53581862646), (15950654613, 60584413914), (16337882303, 68366955389), (16757612081,
   77007964435), (17141166134, 86583473164), (17515255381, 97161508723), (17925627657,
   108835966456), (18296969390, 121697557243), (18667540031, 135828321134), (19058945921,
   151337114243), (19400919124, 168318515123), (19797064117, 186886939490), (20124244129,
   207152291337), (20510050324, 229232829084), (20839086049, 253257770262), (21199712792,
   279347358330), (21550621676, 307655934084), (21873403831, 338305353135), (22264247245,
   371479038942), (22599132742, 407350847104), (22937293607, 446049817515), (23338642336,
   487812922263), (23705354206, 532861244240), (24074111967, 581369082391), (24457231633,
   633566647687), (24917289998, 689786349882), (25333979120, 750322027757), (25769693870,
   815415378262), (26226273625, 885402393243), (26705587419, 960650045741)]
def LY : List (ℕ × ℕ) :=
  [(324086184206, 8509843260), (108557433527, 55281449335), (77352320297, 105405096563),
   (60924740629, 158366790044), (50359430292, 212193676892), (42684760079, 265672449944),
   (36873235740, 318007075765), (32243363523, 368726140603), (28413599926, 417466305648),
   (25085497778, 463874565340), (22368640804, 507820352108), (19953994993, 549286290848),
   (17837151770, 588171726358), (16027769427, 624542450342), (14345212767, 658413178575),
   (12910929729, 689833527977), (11620330660, 718954686511), (10426873455, 745816978826),
   (9397395879, 770535807778), (8461293377, 793266612010), (7591023304, 814076227084),
   (6833560227, 833083817057), (6145882236, 850438240516), (5521892632, 866243322421),
   (4945691288, 880588357233), (4436980264, 893580603916), (3976238378, 905338669502),
   (3559059421, 915957032157), (3181751731, 925525988069), (2840902559, 934131707679),
   (2533355966, 941855882204), (2256194097, 948775500719), (2006720858, 954962737104),
   (1782447350, 960484927824), (1579385432, 965402141345), (1396756219, 969769216046),
   (1235296206, 973642358503), (1090737095, 977073766740), (957981303, 980102750537), (843533776,
   982771425144), (738580881, 985119086196), (647583866, 987179057163), (564155371, 988982168478),
   (492167909, 990555808463), (428026053, 991928013597), (370851627, 993120338896), (320645887,
   994153171596), (276681074, 995045926699), (238067737, 995815691148), (204272216, 996477491716),
   (174553539, 997044499845), (148834540, 997528702001), (126614705, 997941250201), (107167089,
   998291481256), (90520044, 998587702579), (76059934, 998837357430), (63770921, 999046955338),
   (53218134, 999222337360), (44213258, 999368415568), (36572837, 999489548421), (30123800,
   999589562557), (24706609, 999671787844), (20127560, 999739025838), (16344388, 999793725205),
   (13171379, 999837993396), (10563602, 999873592430), (8420639, 999902066651), (6659744,
   999924685913), (5238615, 999942532657), (4085346, 999956518125), (3163040, 999967390427),
   (2427684, 999975776353), (1846875, 999982188101), (1390212, 999987043681), (1036588,
   999990683854), (764326, 999993385211), (556278, 999995366109), (400044, 999996800588), (283588,
   999997826035), (197800, 999998548116), (135719, 999999048394), (91428, 999999389114), (60287,
   999999616687), (38900, 999999765467), (24461, 999999860509), (14945, 999999919618), (8844,
   999999955301), (5044, 999999976133), (2757, 999999987835), (1436, 999999994124), (705,
   999999997336), (323, 999999998878), (137, 999999999568), (52, 999999999851), (16,
   999999999953), (7, 999999999988)]
def LZ : List (ℕ × ℕ) :=
  [(109000000000, 323757250), (80000000000, 3546349000), (73000000000, 11767153750), (68000000000,
   26276512000), (64000000000, 47808616000), (62000000000, 77174050000), (60000000000,
   115228656000), (58000000000, 162336970000), (57000000000, 219200646250), (56000000000,
   286707835000), (54000000000, 364514850000), (53000000000, 452639648749), (53000000000,
   552953411249), (52000000000, 665928764999), (51000000000, 790771537249), (50000000000,
   927468749998)]

/-- subset size. -/
@[irreducible] def D : ℕ := 1000000000000

theorem D_eq : D = 10 ^ 12 := by norm_num [D]
theorem two_le_D : 2 ≤ D := by norm_num [D]
theorem D_cast : (D : ℝ) = 10 ^ 12 := by norm_num [D]

noncomputable def Q4 (k : ℕ) : ℝ := (k : ℝ) * (k + 1) * (k + 2) * (k + 3)
def Q4N (k : ℕ) : ℕ := k * (k + 1) * (k + 2) * (k + 3)
theorem Q4_cast (k : ℕ) : ((Q4N k : ℕ) : ℝ) = Q4 k := by simp [Q4, Q4N]
/-- `P3 (10^12 + 1)`. -/
def P : ℕ := (10 ^ 12 + 1) * (10 ^ 12 + 2) * (10 ^ 12 + 3)
theorem P_cast : ((P : ℕ) : ℝ) = P3 (D + 1) := by
  unfold P P3; push_cast; rw [D_cast]; ring

theorem sum_P3 {m n : ℕ} (h : m ≤ n) :
    ∑ r ∈ Finset.Ico m n, P3 (r + 1) = (Q4 n - Q4 m) / 4 := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]; simp only [Q4, P3]; push_cast; ring

/-- weighted sum over a block list. -/
def ws (f : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (w, b) :: t => w * f b + ws f t

/-- upper mean check: consecutive blocks from `s` end at `e`, with block mean of `α` at most
`a/10^12`. -/
def chkU (e : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | s, [] => s == e
  | s, (w, a) :: t => decide (Q4N (s + w) * 10 ^ 12 ≤ Q4N s * 10 ^ 12 + 4 * w * a * P)
      && chkU e (s + w) t

/-- lower mean check, and `b < 10^12`. -/
def chkL (e : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | s, [] => s == e
  | s, (w, b) :: t => decide (Q4N s * 10 ^ 12 + 4 * w * b * P ≤ Q4N (s + w) * 10 ^ 12)
      && decide (b < 10 ^ 12) && chkL e (s + w) t

theorem sum_al {s w : ℕ} :
    ∑ r ∈ Finset.Ico s (s + w), al D r = (Q4 (s + w) - Q4 s) / (4 * P3 (D + 1)) := by
  unfold al
  rw [← Finset.sum_div, sum_P3 (Nat.le_add_right s w)]
  push_cast; field_simp

theorem mean_le {s w a : ℕ} (h : Q4N (s + w) * 10 ^ 12 ≤ Q4N s * 10 ^ 12 + 4 * w * a * P) :
    ∑ r ∈ Finset.Ico s (s + w), al D r ≤ w * ((a : ℝ) / 10 ^ 12) := by
  have h' : (Q4N (s + w) : ℝ) * 10 ^ 12 ≤ Q4N s * 10 ^ 12 + 4 * w * a * (P : ℕ) := by
    exact_mod_cast h
  rw [Q4_cast, Q4_cast, P_cast] at h'
  have hP := P3_pos D
  rw [sum_al, div_le_iff₀ (by positivity)]
  have e : (w : ℝ) * ((a : ℝ) / 10 ^ 12) * (4 * P3 (D + 1)) =
      (4 * w * a * P3 (D + 1)) / 10 ^ 12 := by ring
  rw [e, le_div_iff₀ (by positivity)]; linarith

theorem le_mean {s w a : ℕ} (h : Q4N s * 10 ^ 12 + 4 * w * a * P ≤ Q4N (s + w) * 10 ^ 12) :
    w * ((a : ℝ) / 10 ^ 12) ≤ ∑ r ∈ Finset.Ico s (s + w), al D r := by
  have h' : (Q4N s : ℝ) * 10 ^ 12 + 4 * w * a * (P : ℕ) ≤ Q4N (s + w) * 10 ^ 12 := by
    exact_mod_cast h
  rw [Q4_cast, Q4_cast, P_cast] at h'
  have hP := P3_pos D
  rw [sum_al, le_div_iff₀ (by positivity)]
  have e : (w : ℝ) * ((a : ℝ) / 10 ^ 12) * (4 * P3 (D + 1)) =
      (4 * w * a * P3 (D + 1)) / 10 ^ 12 := by ring
  rw [e, div_le_iff₀ (by positivity)]; linarith

/-- generic induction: blockwise lower bounds add up. -/
theorem blocks_U {e : ℕ} (F : ℕ → ℝ) (f : ℕ → ℕ) (κ : ℝ)
    (H : ∀ s w a : ℕ, s + w ≤ e → Q4N (s + w) * 10 ^ 12 ≤ Q4N s * 10 ^ 12 + 4 * w * a * P →
      (w * f a : ℝ) * κ ≤ ∑ r ∈ Finset.Ico s (s + w), F r) :
    ∀ (l : List (ℕ × ℕ)) (s : ℕ), chkU e s l = true →
      s ≤ e ∧ (ws f l : ℝ) * κ ≤ ∑ r ∈ Finset.Ico s e, F r := by
  intro l
  induction l with
  | nil => intro s h; simp only [chkU, beq_iff_eq] at h; subst h; simp [ws]
  | cons x t ih =>
    obtain ⟨w, a⟩ := x
    intro s h
    simp only [chkU, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    refine ⟨by omega, ?_⟩
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right s w) h1]
    have := H s w a h1 h.1
    simp only [ws]; push_cast; linarith

theorem blocks_L {e : ℕ} (F : ℕ → ℝ) (f : ℕ → ℕ) (κ : ℝ)
    (H : ∀ s w a : ℕ, s + w ≤ e → a < 10 ^ 12 →
      Q4N s * 10 ^ 12 + 4 * w * a * P ≤ Q4N (s + w) * 10 ^ 12 →
      (w * f a : ℝ) * κ ≤ ∑ r ∈ Finset.Ico s (s + w), F r) :
    ∀ (l : List (ℕ × ℕ)) (s : ℕ), chkL e s l = true →
      s ≤ e ∧ (ws f l : ℝ) * κ ≤ ∑ r ∈ Finset.Ico s e, F r := by
  intro l
  induction l with
  | nil => intro s h; simp only [chkL, beq_iff_eq] at h; subst h; simp [ws]
  | cons x t ih =>
    obtain ⟨w, a⟩ := x
    intro s h
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    refine ⟨by omega, ?_⟩
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right s w) h1]
    have := H s w a h1 h.1.2 h.1.1
    simp only [ws]; push_cast; linarith

/-! ## forward constant -/

def fl (a b : ℕ) : ℕ := 10 ^ 17 / (10 ^ 12 + a - b)

theorem cell_floor {a b : ℕ} (hb : b < 10 ^ 12) :
    ((fl a b : ℕ) : ℝ) / 10 ^ 5 ≤ (1 + (a : ℝ) / 10 ^ 12 - (b : ℝ) / 10 ^ 12)⁻¹ := by
  have h := Nat.div_mul_le_self (10 ^ 17) (10 ^ 12 + a - b)
  have hc : ((10 ^ 12 + a - b : ℕ) : ℝ) = 10 ^ 12 + a - b := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h' : ((fl a b : ℕ) : ℝ) * (10 ^ 12 + a - b) ≤ 10 ^ 17 := by
    rw [← hc]; exact_mod_cast h
  have hb' : (b : ℝ) < 10 ^ 12 := by exact_mod_cast hb
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hp : 0 < 1 + (a : ℝ) / 10 ^ 12 - (b : ℝ) / 10 ^ 12 := by
    have : (b : ℝ) / 10 ^ 12 < 1 := by rw [div_lt_one (by positivity)]; exact hb'
    have : (0 : ℝ) ≤ (a : ℝ) / 10 ^ 12 := by positivity
    linarith
  rw [← one_div, le_div_iff₀ hp]
  linarith

/-- Jensen on one rank rectangle through one reciprocal tangent. -/
theorem rect_ge {s w a s' w' b : ℕ} (hs' : s' + w' ≤ D) (hb : b < 10 ^ 12)
    (hA : Q4N (s + w) * 10 ^ 12 ≤ Q4N s * 10 ^ 12 + 4 * w * a * P)
    (hB : Q4N s' * 10 ^ 12 + 4 * w' * b * P ≤ Q4N (s' + w') * 10 ^ 12) :
    (w' * fl a b : ℝ) * (w / 10 ^ 5) ≤
      ∑ y ∈ Finset.Ico s' (s' + w'), ∑ x ∈ Finset.Ico s (s + w), (1 + al D x - al D y)⁻¹ := by
  have hf := cell_floor (a := a) hb
  set q := (1 + (a : ℝ) / 10 ^ 12 - (b : ℝ) / 10 ^ 12)⁻¹ with hq
  have hp : 0 < 1 + (a : ℝ) / 10 ^ 12 - (b : ℝ) / 10 ^ 12 := by
    have : (b : ℝ) / 10 ^ 12 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hb
    have : (0 : ℝ) ≤ (a : ℝ) / 10 ^ 12 := by positivity
    linarith
  have hqp : q * (1 + (a : ℝ) / 10 ^ 12 - (b : ℝ) / 10 ^ 12) = 1 := inv_mul_cancel₀ hp.ne'
  have ht : ∀ y ∈ Finset.Ico s' (s' + w'), ∀ x ∈ Finset.Ico s (s + w),
      (2 * q - q ^ 2) - q ^ 2 * al D x + q ^ 2 * al D y ≤ (1 + al D x - al D y)⁻¹ := by
    intro y hy x _
    have hx := den_pos (d := D) x ((Finset.mem_Ico.mp hy).2.trans_le hs')
    rw [← one_div, le_div_iff₀ hx]
    nlinarith [sq_nonneg (q * (1 + al D x - al D y) - 1)]
  refine le_trans ?_ (Finset.sum_le_sum fun y hy => Finset.sum_le_sum (ht y hy))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.add_sub_cancel_left]
  have h1 := mul_le_mul_of_nonneg_left (mean_le hA) (by positivity : 0 ≤ (w' : ℝ) * q ^ 2)
  have h2 := mul_le_mul_of_nonneg_left (le_mean hB) (by positivity : 0 ≤ (w : ℝ) * q ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (w : ℝ) * w')
  have e : (w : ℝ) * w' * q = w * w' * (2 * q - q ^ 2 *
      (1 + (a : ℝ) / 10 ^ 12 - (b : ℝ) / 10 ^ 12)) := by linear_combination ((w : ℝ) * w' * q) * hqp
  linarith

theorem dsum_full {d : ℕ} (f : ℕ → ℕ → ℝ) :
    dsum d f = (∑ r ∈ Finset.Ico 0 d, ∑ s ∈ Finset.Ico 0 d, f r s) - ∑ r ∈ Finset.range d, f r r := by
  rw [← Finset.range_eq_Ico]
  unfold dsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have e1 : ∀ s ∈ Finset.range d, (if r = s then (0 : ℝ) else f r s) =
      f r s - if r = s then f r r else 0 := by
    intro s _; split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp [Finset.mem_range.mp hr]

set_option maxRecDepth 100000 in
theorem chkX : chkU (10 ^ 12) 0 LX = true := by decide
set_option maxRecDepth 100000 in
theorem chkY : chkL (10 ^ 12) 0 LY = true := by decide
set_option maxRecDepth 100000 in
theorem chkZ : chkL (10 ^ 12) 0 LZ = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem total_check : 173480 * 10 ^ 24 ≤ ws (fun a => ws (fl a) LY) LX := by decide

theorem DD_D : DD D = 10 ^ 12 * (10 ^ 12 - 1) := by unfold DD; rw [D_cast]

theorem BD_ge : 173479 / 100000 ≤ B D := by
  have h : DD D * B D = dsum D (fun r s => (1 + al D r - al D s)⁻¹) := by
    unfold B; field_simp [(DD_pos two_le_D).ne']
  rw [dsum_full] at h
  have hX := chkX
  have hY := chkY
  rw [← D_eq] at hX hY
  have hb := (blocks_U (fun x => ∑ y ∈ Finset.Ico 0 D, (1 + al D x - al D y)⁻¹)
    (fun a => ws (fl a) LY) (1 / 10 ^ 5) (fun s w a _ hA => by
      have h2 := (blocks_L (fun y => ∑ x ∈ Finset.Ico s (s + w), (1 + al D x - al D y)⁻¹)
        (fl a) ((w : ℝ) / 10 ^ 5)
        (fun s' w' b hs' hb hB => rect_ge hs' hb hA hB) LY 0 hY).2
      rw [Finset.sum_comm]
      refine le_trans (le_of_eq ?_) h2
      ring) LX 0 hX).2
  have ht : ((173480 * 10 ^ 24 : ℕ) : ℝ) ≤ (ws (fun a => ws (fl a) LY) LX : ℕ) := by
    exact_mod_cast total_check
  have hdiag : ∑ r ∈ Finset.range D, (1 + al D r - al D r)⁻¹ = 10 ^ 12 := by
    simp [D_cast]
  rw [hdiag, DD_D] at h
  generalize B D = b at h ⊢
  generalize ((ws (fun a => ws (fl a) LY) LX : ℕ) : ℝ) = T at hb ht
  push_cast at ht
  norm_num at h hb ht ⊢
  linarith

/-! ## reverse constant -/

/-- integer slope table entry (units `1/100`), at `10^12 (ᾱ_p + ᾱ_q) = z`. -/
def tb (z : ℕ) : ℕ := if 10 ^ 12 ≤ z then 1200 else min 1200 (10 ^ 14 / (10 ^ 12 - z))

theorem tb_le (z : ℕ) : tb z ≤ 1200 := by unfold tb; split_ifs <;> simp

/-- block value of rank `r - s` in the list `l` starting at rank `s`. -/
def bv : ℕ → List (ℕ × ℕ) → ℕ → ℕ
  | _, [], _ => 0
  | s, (w, a) :: t, r => if r < s + w then a else bv (s + w) t r

/-- the reverse slopes: constant on rank rectangles. -/
noncomputable def ph (r s : ℕ) : ℝ := (tb (bv 0 LZ r + bv 0 LZ s) : ℝ) / 100

theorem ph_nonneg (r s : ℕ) : 0 ≤ ph r s := by unfold ph; positivity
theorem ph_le (r s : ℕ) : ph r s ≤ 12 := by
  have : (tb (bv 0 LZ r + bv 0 LZ s) : ℝ) ≤ 1200 := by exact_mod_cast tb_le _
  unfold ph; linarith

/-- blockwise bounds where the integrand may use the block value `bv`. The positive part `f`
and the negative part `g` are tracked separately, so that all arithmetic stays in `ℕ`. -/
theorem blocks_V {e : ℕ} (F : ℕ → ℕ → ℝ) (f g : ℕ → ℕ) (κ : ℝ)
    (H : ∀ s w a : ℕ, s + w ≤ e →
      Q4N s * 10 ^ 12 + 4 * w * a * P ≤ Q4N (s + w) * 10 ^ 12 →
      ((w * f a : ℝ) - w * g a) * κ ≤ ∑ r ∈ Finset.Ico s (s + w), F a r) :
    ∀ (l : List (ℕ × ℕ)) (s : ℕ), chkL e s l = true →
      s ≤ e ∧ ((ws f l : ℝ) - ws g l) * κ ≤ ∑ r ∈ Finset.Ico s e, F (bv s l r) r := by
  intro l
  induction l with
  | nil => intro s h; simp only [chkL, beq_iff_eq] at h; subst h; simp [ws]
  | cons x t ih =>
    obtain ⟨w, a⟩ := x
    intro s h
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    refine ⟨by omega, ?_⟩
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right s w) h1]
    have h3 := H s w a h1 h.1.1
    have e1 : ∑ r ∈ Finset.Ico s (s + w), F (bv s ((w, a) :: t) r) r =
        ∑ r ∈ Finset.Ico s (s + w), F a r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [bv, (Finset.mem_Ico.mp hr).2, ite_true]
    have e2 : ∑ r ∈ Finset.Ico (s + w) e, F (bv s ((w, a) :: t) r) r =
        ∑ r ∈ Finset.Ico (s + w) e, F (bv (s + w) t r) r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have := (Finset.mem_Ico.mp hr).1
      simp only [bv, show ¬ r < s + w by omega, ite_false]
    rw [e1, e2]
    simp only [ws]; push_cast; linarith

def f1 (a b : ℕ) : ℕ := tb (a + b) * (200 * 10 ^ 12 + tb (a + b) * (a + b))
def f2 (a b : ℕ) : ℕ := tb (a + b) ^ 2 * 10 ^ 12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rev_check : ws (fun a => ws (f2 a) LZ) LZ + 49180 * (2 * 10 ^ 36) ≤
    ws (fun a => ws (f1 a) LZ) LZ := by decide

/-- integrand of the reverse constant at slope `tb z / 100`. -/
noncomputable def ri (z : ℕ) (x : ℝ) : ℝ :=
  (tb z : ℝ) / 100 + ((tb z : ℝ) / 100) ^ 2 * (x - 1) / 2

theorem rect_rev {s w a s' w' b : ℕ}
    (hA : Q4N s * 10 ^ 12 + 4 * w * a * P ≤ Q4N (s + w) * 10 ^ 12)
    (hB : Q4N s' * 10 ^ 12 + 4 * w' * b * P ≤ Q4N (s' + w') * 10 ^ 12) :
    ((w' * f1 a b : ℝ) - w' * f2 a b) * (w / (2 * 10 ^ 16)) ≤
      ∑ y ∈ Finset.Ico s' (s' + w'), ∑ x ∈ Finset.Ico s (s + w), ri (a + b) (al D x + al D y) := by
  have e1 : ∀ x y : ℝ, ri (a + b) (x + y) = ((tb (a + b) : ℝ) / 100 - ((tb (a + b) : ℝ) / 100) ^ 2 / 2)
      + ((tb (a + b) : ℝ) / 100) ^ 2 / 2 * x + ((tb (a + b) : ℝ) / 100) ^ 2 / 2 * y := by
    intro x y; unfold ri; ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.add_sub_cancel_left]
  have h1 := mul_le_mul_of_nonneg_left (le_mean hA)
    (by positivity : 0 ≤ (w' : ℝ) * (((tb (a + b) : ℝ) / 100) ^ 2 / 2))
  have h2 := mul_le_mul_of_nonneg_left (le_mean hB)
    (by positivity : 0 ≤ (w : ℝ) * (((tb (a + b) : ℝ) / 100) ^ 2 / 2))
  simp only [f1, f2]; push_cast
  linarith

theorem Rv_ge : 49179 / 10000 ≤ R1 D ph + R2 D ph / 2 := by
  have hD := DD_pos two_le_D
  have h : DD D * (R1 D ph + R2 D ph / 2) =
      dsum D (fun r s => ri (bv 0 LZ r + bv 0 LZ s) (al D r + al D s)) := by
    have e : DD D * (R1 D ph + R2 D ph / 2) =
        dsum D ph + dsum D (fun r s => ph r s ^ 2 * (al D r + al D s - 1)) / 2 := by
      unfold R1 R2; field_simp
    rw [e]; unfold dsum
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hrs : r = s
    · simp [hrs]
    · simp only [hrs, ite_false, ri, ph]
  rw [dsum_full] at h
  have hZ := chkZ
  rw [← D_eq] at hZ
  have hb := (blocks_V (fun a x => ∑ y ∈ Finset.Ico 0 D, ri (a + bv 0 LZ y) (al D x + al D y))
    (fun a => ws (f1 a) LZ) (fun a => ws (f2 a) LZ) (1 / (2 * 10 ^ 16)) (fun s w a _ hA => by
      have h2 := (blocks_V (fun b y => ∑ x ∈ Finset.Ico s (s + w), ri (a + b) (al D x + al D y))
        (f1 a) (f2 a) ((w : ℝ) / (2 * 10 ^ 16))
        (fun s' w' b _ hB => rect_rev hA hB) LZ 0 hZ).2
      rw [Finset.sum_comm]
      refine le_trans (le_of_eq ?_) h2
      ring) LZ 0 hZ).2
  have ht : ((ws (fun a => ws (f2 a) LZ) LZ : ℕ) : ℝ) + 49180 * (2 * 10 ^ 36) ≤
      ((ws (fun a => ws (f1 a) LZ) LZ : ℕ) : ℝ) := by exact_mod_cast rev_check
  have hdiag : ∑ r ∈ Finset.range D, ri (bv 0 LZ r + bv 0 LZ r) (al D r + al D r) ≤
      84 * 10 ^ 12 := by
    have hle : ∀ r ∈ Finset.range D, ri (bv 0 LZ r + bv 0 LZ r) (al D r + al D r) ≤ 84 := by
      intro r hr
      have h1 := al_lt_one (Finset.mem_range.mp hr)
      have h2 := ph_nonneg r r
      have h3 := ph_le r r
      have e : ri (bv 0 LZ r + bv 0 LZ r) (al D r + al D r) =
          ph r r + ph r r ^ 2 * (al D r + al D r - 1) / 2 := rfl
      rw [e]
      have h4 : ph r r ^ 2 ≤ 144 := by nlinarith
      nlinarith [sq_nonneg (ph r r)]
    refine (Finset.sum_le_sum hle).trans ?_
    simp [D_cast]; linarith
  rw [DD_D] at h
  generalize R1 D ph + R2 D ph / 2 = v at h ⊢
  generalize ((ws (fun a => ws (f1 a) LZ) LZ : ℕ) : ℝ) = T1 at hb ht
  generalize ((ws (fun a => ws (f2 a) LZ) LZ : ℕ) : ℝ) = T2 at hb ht
  generalize ∑ r ∈ Finset.range D, ri (bv 0 LZ r + bv 0 LZ r) (al D r + al D r) = dg at h hdiag
  norm_num at h hb ht hdiag ⊢
  linarith

/-- the combined marginal coefficient is nonpositive: `λ R₂ / 2 ≤ B`. -/
theorem marginal_sign : 1 / 168 * R2 D ph / 2 ≤ B D := by
  have hD := DD_pos two_le_D
  have h : R2 D ph ≤ 144 := by
    unfold R2
    rw [div_le_iff₀ hD, mul_comm, ← dsum_const D 144]
    refine dsum_le fun r hr s hs _ => ?_
    have h1 := al_lt_one hr
    have h2 := al_lt_one hs
    have h3 := ph_nonneg r s
    have h4 := ph_le r s
    have h5 : ph r s ^ 2 ≤ 144 := by nlinarith
    nlinarith [sq_nonneg (ph r s)]
  have := BD_ge
  linarith

/-- **End-to-end:** `liminf |A ∩ [1,N]| / N^(1/3) < 1196/1000`. -/
theorem erdos_41_liminf_lt_1196 (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < 1196 / 1000 := by
  have h := liminf_le_rev A h_triple h_infinite two_le_D (u := 1 / 12) (lm := 1 / 168)
    (b := 17536 / 10000) ph
    (by norm_num) (by norm_num) (by norm_num) ph_nonneg
    (fun r s => by have := ph_le r s; linarith) marginal_sign (by norm_num)
    (by have h1 := BD_ge; have h2 := Rv_ge; linarith)
  exact h.trans_lt (cbrt_lt (by norm_num) (by norm_num) (by norm_num))

end Erdos41RevTable
