# External-Referee Audit Bridge — Erdős Problem #41 (`5ufbkv` Addendum)

This document resolves the two audit checkpoints highlighted in public review [`5ufbkv`](https://erdosproblemaday.com/submission/5ufbkv):
1. **1-to-1 Certificate-to-Inequality Chain Table**: maps every key in `global_witness.json` and every check in `verify_certificate.py` (and dual checker `audit_certificate.py`) to the exact inequality in `proofs/coupled_anchor_113855_proof.md` from the definition of $L := \liminf_{N\to\infty} |A \cap [1, N]| / N^{1/3}$ down to $F Q^3 > 3$.
2. **Reproducible Lean 4 Kernel Build Specification**: exact toolchain (`leanprover/lean4:v4.37.1` + `Mathlib4` `v4.37.x`) and single-command cold replay instructions.

---

## 1. End-to-End Analytic Reduction Chain (from $\liminf$ to Finite Rational Certificate)

Let $A = \{0 < a_1 < a_2 < \cdots\} \subseteq \mathbb{N}$ satisfy the multiset $B_3$ condition (`NtupleCondition A 3`), and let $0 < c < L := \liminf_{N\to\infty} A(N)/N^{1/3}$, $C := c^{-3}$ (so $a_j \le C j^3$ eventually).
- **Step A (Global Signed $(2,1)$-Injectivity & Asymmetric Harmonic Budget, §1 Eq. (1) + `lean/SignedBudget.lean`)**:
  On $\{(i,j,k) : 1 \le i \le j,\, k \ge 1,\, k \notin \{i,j\}\}$, $(i,j,k) \mapsto s = a_i + a_j - a_k \in \mathbb{Z}$ is injective (`s = 0` at most once). Weighting by $P_\lambda(s) = 1/s$ ($s>0$), $\lambda/(-s)$ ($s<0$) with $\lambda = 19/250$ and averaging harmonically via $\mathbb{E}_M f = H_M^{-1}\sum_{j=1}^M f(j)/j$ over floored rank cells $(i,k) = (\lfloor t j\rfloor, \lfloor u j\rfloor)$ gives for every finite cutoff $S > 1$:
  $$\int_{(0,1)^2 \cup \{0 < t < 1 < u < S\}} W_M(t,u)\,dt\,du \;\le\; \frac{C}{H_M}\bigl(H_{2a_M} + \lambda H_{a_{\lfloor SM\rfloor}}\bigr) \;\le\; 3 C (1 + \lambda) + o_S(1).$$
- **Step B (Small-Trial Split & Eventual Lower Support, §1.1 & §2 Eq. (2))**:
  If $c < c_0 := 113/100$, arithmetic $F c_0^3 < 3$ gives $3c^{-3} > F$ directly. For $c \ge c_0$, finite packing $j^2(j-1)/2 \le 3a_j + 1$ gives eventual $X_j := a_j/(C j^3) \in [m, 1]$ with $m := 6/25 < c_0^3/6$. By §2 Eq. (2), $\sup_{s \in [\alpha,\beta]} |\mathbb{E}_M f(X_{\lfloor sj\rfloor}) - \mathbb{E}_M f(X_j)| = O(H_M^{-1})$, yielding a common weak limit $\mu$ on $[m, 1]$ along a subsequence with mean $q = 1 - d \in [m, 1]$ and reciprocal Jensen surplus $R := \int x^{-1} d\mu - q^{-1} \ge 0$.
- **Step C (Finite-$M$ Fubini Coupled Random-Anchor Ordinary Surplus, §3 Eqs. (3)–(4))**:
  At finite $M$, $\Delta_{s,M} := \mathbb{E}_M[X_{\lfloor sj\rfloor}/X_j^2 - 1/X_j]$ satisfies $-O(H_M^{-1}) \le \Delta_{s,M} \le (1 + m^{-1/2})^2 R_M + O(H_M^{-1/2}) \le 10 R_M + O(H_M^{-1/2})$ (`H = 10`). Mixing fraction $\chi(t,u) \in [0,1]$ of the random-anchor tangent at $X_j(1 \pm a)$ with $1 - \chi(t,u)$ of the paired deterministic tangent at $q_M(1 \pm a)$ ($a = t^3 - u^3$) and applying **finite-$M$ Fubini** over the $1024 \times 1024$ off-diagonal compact mesh $[8/1024, 1016/1024]^2$ plus disjoint pointwise corner refinements yields:
  $$\liminf_{M\to\infty} \int_{(0,1)^2} W_M\,dt\,du \;\ge\; \frac{B}{1 - d} + K R.$$
- **Step D (Dual Inner/Outer Reverse Deficit Pooling & Exact-Sign Tail, §4)**:
  On $\{0 < t < 1 < u \le 3\}$, inner fibers ($1 + t^3 > u^3$, pooled over $u$ at fixed $t$ against $y_j = 1 - (X_j + t^3 Z_j(t))/(1+t^3)$) and outer fibers ($u^3 > 1 + t^3$, pooled over $t$ at fixed $u$ against $y_j = 1 - Z_j(u)$ with deterministic clip $-x \le t^3$) bound wrong-sign charges across the $441$-box partition of $y \in [0, 1]$ by $\widehat{m}_f y_j + k_f y_j^2/(1 - y_j)$, spending total rate $k_* = \sum f k_f \le K$ against the coupled surplus $K R$ via convexity of $\phi(z) = (1-z)^2/z$ ($\mathbb{E}_\mu \phi(X) = d^2/(1-d) + R$). On $u \ge V = 3$, $m u^3 - (1+t^3) \ge 112/25 > 0$ fixes strict negative sign everywhere, so reciprocal Jensen + order-$J=4$ geometric series truncation gives $T/(1-d)$ at zero surplus cost.
- **Step E (Normalized Convex Envelope & Zero-Slope Dual Tangent Certificate, §5)**:
  Combining Steps A–D, discarding $(K - k_*) R \ge 0$, and dividing by $1 + \lambda = 269/250$ gives for every active allocation $i \in \{200, 201\}$:
  $$3 C \;\ge\; G_i(d) \;=\; \frac{P_i}{1 - d} + A_i + D_i d, \qquad (P_i, A_i, D_i) = \frac{(B + T - k_{*,i},\, \alpha_i + k_{*,i},\, \beta_i + k_{*,i})}{1 + \lambda}.$$
  Taking exact affine tangents to convex $G_{201}$ (slope $s_1 < 0$) and $G_{200}$ (slope $s_2 > 0$) at $d_0 = 6317/100000$ and forming their unique zero-slope convex combination certifies $\inf_{d \in [0,1)} \max(G_{201}(d), G_{200}(d)) \ge F = 20329/10000$, whence $L \le (3/F)^{1/3} < Q = 22771/20000 = 1.13855$.

---

## 2. Line-by-Line Certificate-to-Inequality Mapping Table

| Certificate Field / Verifier Function & Lines (`verify_certificate.py`) | Exact Mathematical Inequality / Identity Certified | Proof Step & Independent Cross-Check |
|---|---|---|
| `global_witness.json:"F"=[20329,10000]`, `"Q"=[22771,20000]`, `TRIAL_FLOOR=113/100` (`verify`: L380–383) | $c_0 < Q$, $F c_0^3 < 3$ (`slack = 667346887/10^10 > 0`), and $F Q^3 > 3$ (`slack = 28231745403619/(8·10^16) > 0`), proving $(3/F)^{1/3} < 22771/20000 = 1.13855$ and handling small trials $c < 113/100$. | §1.1 & §5; dual-checked in `audit_certificate.py`; tamper test inflates `F` to `51/25` and confirms rejection. |
| `SUPPORT_FLOOR=6/25`, `H=10` (`enclosure`: L157–160) | $c_0^3 / 6 > m = 6/25$ (eventual lower support $X_j \in [6/25, 1]$) and $m(H - 1 - 1/m)^2 > 4 \iff (1 + m^{-1/2})^2 < 10 = H$, certifying $\Delta_{s,M} \le 10 R_M + o(1)$. | §1.1 & §3 Eq. (3) finite-$M$ Cauchy–Schwarz coupling constant. |
| `global_witness.json:"ordinary_n"=2048` (`ordinary`: L32–55, L334) | Two-chart polynomial Jensen lower sum on $2048 \times 2048$ mesh with $D_1, D_2 \ge 1$ and $10^{-18}$ floor: $B = \frac{1736736319723816557}{10^{18}} \le B_* = \int_{(0,1)^2} \frac{dt\,du}{1 + t^3 - u^3}$. | §3 Eq. (4) & "Two-chart polynomial Jensen lower sum for $B_*$". |
| `baseline(512)` (`verify_certificate.py`: L78–89, L165) | Paired deterministic-anchor Jensen lower sum in $(t, r=u/t)$ ($2t\,dt\,dr$) on $512 \times 512$ mesh: $K_{\text{base}} = \frac{660133301257401905}{10^{18}} \le 2\int_{0<u<t<1} p(t^3 - u^3)\,dt\,du$. | §3 item 1 ("Paired deterministic anchor"). |
| `pooled(1024, 8, 1016)` & `endpoints` (`verify_certificate.py`: L92–132, L166) | Finite-$M$ Fubini $1024$-bin mask ledger on $[8/1024, 1016/1024]^2$ ($i \ge k+2$, $\chi \in 10^{-12}\mathbb{Z} \cap [0,1]$), flooring $h(a_{\min}), w(a_{\min})$ and ceiling $w(a_{\max}), 10((k+1)/1024)^3 \max(0,-\text{net}[k])$: $K_{\text{pool}} = \frac{380324455820492569}{10^{18}}$. | §3 item 2 & finite-$M$ Fubini mask integral $\int \chi h + 10\int \min(0, b(s))\,ds$. |
| `outside(512, 4, 508, 6)` & `pointwise_box` (`verify_certificate.py`: L135–155, L167–175) | Disjoint off-mask pointwise gain $2\max(0, h(a_{\min}) - 10 u_{\max}^3 w(a_{\max}))$ outside $[4/512, 508/512]^2$ plus $6$ octadic corner refinements, yielding total ordinary surplus $K = K_{\text{base}} + K_{\text{pool}} + K_{\text{out}} = \frac{1071916721725964707}{10^{18}} \le K_*$. | §3 Eq. (4) & "Surplus lower enclosure $K \le K_*$". |
| `global_witness.json:"weights"=[19,250]`, `"edges"`, `"tail_J"=4` (`setup`: L287–301) | Validates $\lambda = 19/250 \in (0,1]$, partition monotonicity, cutoff $V = 3$, strict negative tail sign $m V^3 = 162/25 > 2 \ge 1 + t^3$, and exact order-$4$ geometric reciprocal Jensen lower bound $T = \frac{262196280427}{60935025060000}$. | §1 Eq. (1) (`lean/SignedBudget.lean`) & §4 ("Sign-Fixed Reciprocal Tail $u \ge V=3$"). |
| `global_witness.json:"ys"`, `"families"`, `"rden"=10^7` (`Region.row` & `Region.menu`: L188–285) | For every selected inner/outer cell, enforces strict sign geometry $b_{\max} < a_{\min}$, $r > 0$, zero charge on first deficit box `[0, y_1]` (`sums[0] == 0`), upper-rounded $441$-box wrong-sign penalty $\widehat{m}_f y + k_f y^2/(1-y)$ at $10^{-14}$, and floored fiber affine gains $(\alpha, \beta)$. | §4 ("Dual Inner/Outer Reverse Deficit Pooling" & convexity of $\phi(z) = (1-z)^2/z$). |
| `global_witness.json:"allocations"`, `"rate_den"=10^6` (`allocation` & `line`: L303–327) | For allocations `201` (menus `4,0`) and `200` (menus `7,0`), verifies $0 \le k_* = \sum f k_f \le K$ (one coupled surplus $K R$ pays both inner + outer pooling!), $B > k_*$, and constructs $G_i(d) = \frac{B + T - k_{*,i}}{1+\lambda}\frac{1}{1-d} + \frac{\alpha_i + k_{*,i}}{1+\lambda} + \frac{\beta_i + k_{*,i}}{1+\lambda} d$. | §5 ("Global Dual Tangent Certificate"). |
| `global_witness.json:"tangents"` at $x = 6317/100000$ (`tangent`, `dual`, `verify`: L355–407) | Computes exact rational tangents $A_i + D_i d \le G_i(d)$ at $d_0 = 6317/100000$, verifies $D_{201} < 0 < D_{200}$, forms unique zero-slope convex weight $w = D_{200}/(D_{200} - D_{201}) \in (0,1)$, and certifies $w A_{201} + (1-w) A_{200} \ge F = 20329/10000$. | §5 final global lower bound $\inf_{d \in [0,1)} \max_i G_i(d) \ge F \implies L \le (3/F)^{1/3} < 1.13855$. |
| `pooled_reverse_witness.json` (`pooled_reverse_verify.py` & `pooled_reverse_audit.py`) | Self-contained 7-witness one-sided fallback envelope certifying $L < 22955201/20000000 = 1.14776005$ without ordinary-square random-anchor coupling. | `proofs/pooled_reverse_114776_proof.md` (independent compact fallback). |

---

## 3. External Theorems Ledger

**Zero external theorems used — 100% elementary / exact rational / Lean 4.**
- Prior bounds by **Green (2001)** ($(7/2)^{1/3} \approx 1.518294$, benchmark-only prior literature), **Parobek (2026)** ($1.199856$, benchmark-only prior record), and **Voskresenskii (2026)** ($53/46 \approx 1.152174$, benchmark-only prior record) are cited solely for historical comparison and are **not used in the proof**.

---

## 4. Reproducible Lean 4 Build Specification (`lean/*.lean`)

- **Pinned Toolchain (`lean-toolchain`)**: `leanprover/lean4:v4.37.1`
- **Lake Configuration (`lakefile.toml` + `lake-manifest.json`)**:
  - `mathlib`: `leanprover-community/mathlib4` @ `v4.37.1` (`rev = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
  - Lean options: `pp.unicode.fun = true` (zero custom compiler flags, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only)
  - Library target: `Erdos41Lean` (`srcDir = "lean"`, `roots = ["SignedBudget", "DiscreteEnergyPlateau", "CantorGeometry"]`)
- **Simple Execution (from the repository root, with [`elan`](https://github.com/leanprover/elan) installed)**:
  ```bash
  lake exe cache get
  lake build
  ```
  *(Or run Python + Lean together in one command: `python3 verify_all.py --with-lean`, or check individual files via `lake env lean lean/SignedBudget.lean`.)*
- **What each Lean 4 file certifies**:
  1. `lean/SignedBudget.lean`: finite asymmetric signed harmonic packing (`signed_harmonic_packing`: $\sum_{a \in s} P_\lambda(f(a)) \le H_p + \lambda H_n$ under injective signed map $f$), underlying Step A Eq. (1).
  2. `lean/DiscreteEnergyPlateau.lean`: finite dyadic $L^2$ plateau correlation and integer cell-overlap lemmas (`finite_plateau_correlation`, `cell_overlap_output`) for Result 3 (`proofs/template_exclusion.md`).
  3. `lean/CantorGeometry.lean`: eight dyadic shell separation and nonresonance lemmas for the continuum Cantor packing barrier (`proofs/gap_condensation.md`).
