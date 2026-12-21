# Coupled Random-Anchor Surplus, Dual Deficit Pooling, and Exact-Sign Tail Bound for Infinite $B_3$ Sets (Erdős Problem #41)

**Theorem (Unconditional $\liminf$ Upper Bound for Infinite $B_3$ Sets).** Let $A \subseteq \mathbb{N}$ be an infinite set satisfying the multiset $B_3$ condition (`NtupleCondition A 3` in Google DeepMind *Formal Conjectures*): any two $3$-element multisets of elements of $A$ with equal sums coincide, allowing repeated summands. Set $A(N) := |A \cap [1, N]|$ and $L := \liminf_{N \to \infty} A(N)/N^{1/3}$. Then
$$L \;\le\; \left(\frac{3}{F}\right)^{1/3} \;<\; Q \;=\; \frac{22771}{20000} \;=\; 1.13855, \qquad F \;=\; \frac{20329}{10000} \;=\; 2.0329 \quad \left(\frac{3}{F} \approx 1.47572433\right).$$

> **Scope note:** This is an unconditional quantitative **partial result** on Erdős Problem #41; a positive upper bound does not establish the conjectured $L = 0$ and provides no infinite counterexample. It strictly improves the classical finite-$B_3$ upper bound $(7/2)^{1/3} \approx 1.518294$ (Green, 2001; refined to $\approx 1.51546$), the first-moment cubic-sublevel bound $1.199856\dots$ (Parobek, Nov 2026), the asymmetric rank-kernel bound $53/46 \approx 1.152174$ ($L^3 < 1.529$, Voskresenskii, Dec 20, 2026, `doi:10.5281/zenodo.25465347`), and our elementary pooled-reverse fallback $22955201/20000000 = 1.14776005$ (`proofs/pooled_reverse_114776_proof.md`).

All finite rational inequalities in this proof are deterministically checked from the primitive integer witness `global_witness.json` by **two independent zero-argument pure-Python 3 scripts** (`verify_certificate.py` and `audit_certificate.py`, neither importing or invoking the other). The finite signed harmonic packing inequality is also kernel-verified in Lean 4 (`lean/SignedBudget.lean`, zero `sorry`, standard axioms only).

---

## 1. Global Signed $(2,1)$-Injectivity, Rank Cells, and Asymmetric Harmonic Budget

Delete $0$ from $A$ if present: $A(N) = |A \cap [1, N]|$ is unchanged and the multiset $B_3$ condition persists. Enumerate the remaining positive elements as $0 < a_1 < a_2 < \cdots$, setting $a_0 := 0$ solely to extend floor formulas.

Consider all index triples $(i, j, k)$ with $1 \le i \le j$, $k \ge 1$, and $k \notin \{i, j\}$. These uniquely parametrize all pairs $(P, Q)$ of disjoint multisets in $A$ with $|P| = 2$ and $|Q| = 1$. The signed difference map
$$(i, j, k) \;\longmapsto\; s \;=\; a_i + a_j - a_k \;\in\; \mathbb{Z}$$
is strictly injective on this entire domain: if $a_i + a_j - a_k = a_{i'} + a_{j'} - a_{k'}$, cross-addition yields $a_i + a_j + a_{k'} = a_{i'} + a_{j'} + a_k$, so multiset $B_3$ uniqueness forces $\{a_i, a_j, a_{k'}\} = \{a_{i'}, a_{j'}, a_k\}$. Since $a_k \notin \{a_i, a_j\}$, $a_k$ must match $a_{k'}$, giving $k = k'$; cancelling that entry identifies the unordered positive multisets and hence $(i, j) = (i', j')$ (including when $i = j$ or $s = 0$). In particular, **$s = 0$ occurs for at most one triple in the entire infinite set $A$**; discard its base rank $j$ if such a triple exists.

Fix $\lambda = \frac{19}{250} \in (0, 1]$ and define the asymmetric signed reciprocal weight
$$P_\lambda(s) \;:=\; \begin{cases} 1/s, & s > 0, \\ \lambda / (-s), & s < 0, \\ 0, & s = 0. \end{cases}$$

Let $0 < c < L$ be a trial lower density and put $C := c^{-3}$. Since $A(a_j) = j$, the definition of $L$ gives $a_j \le C j^3$ for all sufficiently large $j$, and a global finite constant $K$ satisfies $a_j \le K j^3$ for all $j \ge 1$. Write
$$H_M \;:=\; \sum_{j=1}^M \frac{1}{j}, \qquad \mathbb{E}_M f \;:=\; \frac{1}{H_M} \sum_{j=1}^M \frac{f(j)}{j}.$$

For rank ratios $(t, u)$, take base rank $j$ and floored indices $i = \lfloor t j \rfloor$, $k = \lfloor u j \rfloor$ on the ordinary square $O = (0, 1)^2$ and the reverse strip $\{0 < t < 1 < u\}$. Define $w_j(t, u) := C j^3 P_\lambda(a_i + a_j - a_k)$ on valid cells (where $i \ge 1$, $k \ge 1$, $k \notin \{i, j\}$, and $j$ is not the unique zero-output base rank), and $w_j(t, u) := 0$ otherwise. Set $W_M := \mathbb{E}_M w_j$. Each floored cell has area $j^{-2}$ in $dt\,du$, and $j^{-1} \cdot C j^3 \cdot j^{-2} = C$ identically.

For any fixed finite reverse cutoff $S > 1$ and $j \le M$, positive outputs satisfy $1 \le s \le 2 a_M$, while negative outputs satisfy $1 \le -s \le a_{\lfloor S M \rfloor}$. By global signed injectivity (formalized for finite domains in `lean/SignedBudget.lean`, theorem `signed_harmonic_packing`), each positive integer in $[1, 2a_M]$ and each negative integer in $[-a_{\lfloor SM \rfloor}, -1]$ is hit at most once:
$$\int_{O \,\cup\, \{0 < t < 1 < u < S\}} W_M(t, u)\,dt\,du \;\le\; \frac{C}{H_M}\bigl(H_{2a_M} + \lambda H_{a_{\lfloor SM \rfloor}}\bigr) \;\le\; 3 C (1 + \lambda) + o_S(1) \quad (M \to \infty). \tag{1}$$

### Eventual Lower Support and Small-Trial Split
Among the first $j$ positive elements of $A$, choosing the negative entry in $j$ ways and a disjoint $2$-element multiset (allowing repetition) from the remaining $j-1$ elements in $\binom{j}{2}$ ways gives $j\binom{j}{2}$ distinct integer values in $[-a_j, 2a_j]$, whence $j^2(j-1)/2 \le 3 a_j + 1$. For $X_j := a_j/(C j^3)$, this implies $\liminf_{j \to \infty} X_j \ge c^3 / 6$.

Set $c_0 := \frac{113}{100}$ and $m := \frac{6}{25}$. If $0 < c < c_0$, the exact rational check $F c_0^3 < 3$ (`3 - (20329/10000)*(113/100)^3 = 667346887/10000000000 > 0`) immediately yields $3 c^{-3} > 3 c_0^{-3} > F$. Hence we assume $c_0 \le c < L$, for which $c^3/6 \ge c_0^3/6 > m$ (`slack = 2897/6000000 > 0`), so $X_j \in [m, 1]$ holds for all sufficiently large $j$.

---

## 2. Uniform Finite-Harmonic Marginals and Common Limiting Law

For bounded test calculations, clip $X_j$ into $[m, 1]$ (assigning $m$ at rank $0$); on any compact ratio interval $[\alpha, \beta] \subset (0, \infty)$, clipping alters only a uniformly bounded initial segment of ranks $j$. For any Lipschitz test $f$ on $[m, 1]$,
$$\sup_{s \in [\alpha, \beta]} \bigl|\mathbb{E}_M f(X_{\lfloor s j \rfloor}) - \mathbb{E}_M f(X_j)\bigr| \;=\; O(H_M^{-1}). \tag{2}$$
Indeed, compare the unnormalized harmonic sum on $[j, j+1)$ with the $dx/x$ integral of $f(\operatorname{clip}(a_{\lfloor s x \rfloor}/(C(sx)^3)))$ on $[1, M+1]$: harmonic-weight and denominator-floor replacements cost summable $O(j^{-2})$ past a bounded segment, numerator variation costs at most a constant times $\sum_{j=1}^M (a_{\lfloor s(j+1) \rfloor} - a_{\lfloor s j \rfloor})/j^4 = O_\beta(1)$ by summation by parts and $a_n = O(n^3)$, and substituting $z = sx$ changes endpoint integrals by at most $2|\log s|\,\|f\|_\infty$ before dividing by $H_M$.

By compactness and uniform Lipschitz approximation, extract a single subsequence of $M \to \infty$ along which the base harmonic empirical law of $X_j$ converges weakly to a probability measure $\mu$ on $[m, 1]$; by (2), $X_{\lfloor v j \rfloor}$ and $Z_j(v) := a_{\lfloor v j \rfloor}/(C(vj)^3)$ converge weakly to the **same** marginal $\mu$ for every fixed $v > 0$ along that same subsequence. Write
$$q \;:=\; \int x\,d\mu, \qquad d \;:=\; 1 - q \in [0, 1 - m], \qquad R \;:=\; \int \frac{1}{x}\,d\mu - \frac{1}{q} \;\ge\; 0,$$
and let $q_M := \mathbb{E}_M X_j$, $R_M := \mathbb{E}_M[1/X_j] - 1/q_M$ for the clipped finite law, so $q_M \to q$ and $R_M \to R$.

---

## 3. Coupled Random-Anchor Ordinary Surplus (Finite-$M$ Fubini)

For the clipped variables $X = X_j$ and $Y = X_{\lfloor s j \rfloor}$ at finite $M$, define the measurable step function
$$\Delta_{s, M} \;:=\; \mathbb{E}_M\left[\frac{Y}{X^2}\right] - \mathbb{E}_M\left[\frac{1}{X}\right] \;=\; \mathbb{E}_M\left[\frac{(Y - X)^2}{X^2 Y}\right] + \mathbb{E}_M\left[\frac{1}{X}\right] - \mathbb{E}_M\left[\frac{1}{Y}\right].$$
Splitting $\frac{Y - X}{X\sqrt{Y}} = \frac{Y - q_M}{q_M\sqrt{Y}} + \frac{q_M - X}{q_M\sqrt{X}}\sqrt{\frac{Y}{X}}$ and using $Y \le 1$, $X \ge m$, $\mathbb{E}_M[(X - q_M)^2/(q_M^2 X)] = R_M$, and (2) on the uniformly Lipschitz family $x \mapsto (x - q_M)^2/(q_M^2 x)$ and $x \mapsto 1/x$ yields uniformly on every compact ratio interval $[\alpha, \beta] \subset (0, \infty)$:
$$-O(H_M^{-1}) \;\le\; \Delta_{s, M} \;\le\; \left(1 + \frac{1}{\sqrt{m}}\right)^2 R_M + O(H_M^{-1/2}) \;\le\; 10 R_M + O(H_M^{-1/2}), \tag{3}$$
since $(1 + \sqrt{25/6})^2 < (1 + 21/10)^2 = 961/100 < 10$. No independence or limiting joint law across ratios is assumed.

On the triangle $0 < u < t < 1$, set $a := t^3 - u^3 > 0$, $y := (a_{\lfloor t j \rfloor} - a_{\lfloor u j \rfloor})/(C j^3)$, and consider the half-sum of the two transposed ordinary reciprocals at actual unclipped positive ranks $X_j \pm y > 0$ (omitting the finitely many initial ranks where floors vanish or collide):
1. **Paired deterministic anchor** at $b_\pm = q_M(1 \pm a)$: the identity $z^{-1} = 2 b^{-1} - z b^{-2} + (z - b)^2/(b^2 z)$ with $(1 \pm a)^2 \le (1 + a)^2$ and weighted Cauchy–Schwarz gives mean half-sum lower bound
   $$\frac{1}{q_M(1 - a^2)} + p(a) R_M + o(1), \qquad p(a) := \frac{1}{(1 + a)^2}.$$
2. **Random anchor** at $b_\pm = X_j(1 \pm a)$: the tangent half-sum equals $\frac{1}{X_j(1 - a^2)} + w(a)\frac{y - a X_j}{X_j^2}$ with $w(a) := \frac{2a}{(1 - a^2)^2}$, whose finite-$M$ harmonic mean is
   $$\frac{1/q_M + R_M}{1 - a^2} + w(a)\bigl(t^3 \Delta_{t, M} - u^3 \Delta_{u, M}\bigr) + O(H_M^{-1})$$
   uniformly on any compact region bounded away from $0$, $1$, and the diagonal $t = u$.

Choose a piecewise constant mask $\chi(t, u) \in [0, 1]$ supported strictly inside the compact off-diagonal mesh $[8/1024, 1016/1024]^2 \cap \{t > u\}$ (`i >= k + 2` on the $1024$-grid), taking fraction $\chi$ of the random-anchor bound and $1 - \chi$ of the paired bound. Put $h(a) := \frac{1}{1 - a^2} - p(a) = \frac{2a}{(1 - a)(1 + a)^2}$. Applying Fubini **at finite $M$** to the bounded finite-$M$ terms on the mask collects both occurrences of $\Delta_{s, M}$ with bounded coefficient
$$b(s) \;:=\; s^3 \left(\int_{u < s} \chi(s, u)\,w(s^3 - u^3)\,du - \int_{t > s} \chi(t, s)\,w(t^3 - s^3)\,dt\right),$$
so (3) gives a limiting mask gain above the paired baseline of at least $R \bigl[\int \chi h + 10 \int \min(0, b(s))\,ds\bigr]$. Off the compact mask square, disjoint pointwise boxes use the pointwise lower gain $R \max(0, h(a) - 10 u^3 w(a))$ (from $\Delta_{t, M} \ge -o(1)$ and $\Delta_{u, M} \le 10 R_M + o(1)$), and remaining points retain the paired baseline $p(a) R$ via Fatou. Multiplying triangle integrals by $2$ converts the half-sum to the full square $O = (0, 1)^2$, yielding
$$\liminf_{M \to \infty} \int_O W_M\,dt\,du \;\ge\; \frac{B_*}{q} + K_* R, \qquad B_* := \int_O \frac{dt\,du}{1 + t^3 - u^3}. \tag{4}$$

### Certified Rational Enclosures of $B_*$ and $K_*$
- **Two-chart polynomial Jensen lower sum for $B_*$**: Substituting $w = 1 - u$ and splitting at $w = t^3$ via $(t, w) = (x, r x^3)$ (Jacobian $x^3$, integrand $1/D_1$ with $D_1 = 1 + 3r - 3x^3 r^2 + x^6 r^3 \ge 1$) and $(t, w) = (rx, x^3)$ (Jacobian $3x^3$, integrand $3/D_2$ with $D_2 = 3 - 3x^3 + x^6 + r^3 \ge 1$) removes the corner singularity completely. Exact polynomial cell means on the $2048 \times 2048$ mesh with Jensen and per-cell floor at $10^{-18}$ yield subtotals $492444798361461669$ and $1244291521362354888$, certifying
  $$B \;=\; \frac{1736736319723816557}{10^{18}} \;\le\; B_*.$$
- **Surplus lower enclosure $K \le K_*$**:
  1. *Paired baseline*: change variables $u = r t$ ($2t\,dt\,dr$) on the $512 \times 512$ mesh, apply Jensen to $p(a)$ using $\mathbb{E}[a] = \mathbb{E}[t^3]\mathbb{E}[1 - r^3]$, and floor at $10^{-18}$ -> `660133301257401905 / 10^18`.
  2. *Pooled $1024$-bin mask ledger*: over bins $8 \dots 1015$ (`438,034` off-diagonal cells, $\chi$ in units of $10^{-12}$), both $h$ and $w$ are strictly increasing on $[0, 1)$, so $h(a_{\min}), w(a_{\min})$ rounded down and $w(a_{\max})$ rounded up at $10^{-18}$ bound `net[k]` uniformly on bin $k$; subtracting $\lceil 10 ((k+1)/1024)^3 \max(0, -\text{net}[k]) \rceil$ from the reward and flooring after $\times 2/1024^2$ -> `380324455820492569 / 10^18`.
  3. *Disjoint off-mask fallback*: mesh $N = 512$ outside $[4/512, 508/512]^2$ plus $6$ successive $8\times$ refinements of the omitted corner $((N-1)/N, 1) \times (0, 1/N)$ -> `31458964648070233 / 10^18`.
  Summing the three pieces certifies
  $$K \;=\; \frac{1071916721725964707}{10^{18}} \;\le\; K_*.$$

---

## 4. Dual Inner/Outer Reverse Deficit Pooling and Exact-Sign Reciprocal Tail

In the reverse strip $0 < t < 1 < u$, write $T = 1 + t^3$, $U = u^3$, and $s = a_{\lfloor t j \rfloor} + a_j - a_{\lfloor u j \rfloor}$:
- **Inside ($T > U$, $u \le 3/2$)**: set $(x, a, b, p, n) = (s/(Cj^3), T, U, 1, \lambda)$ and pool over **$u$ at fixed $t$** using the $u$-independent deficit $y_j = 1 - (X_j + t^3 Z_j(t))/T \in [0, 1)$.
- **Outside ($U > T$, $u \le V = 3$)**: set $(x, a, b, p, n) = (-s/(Cj^3), U, T, \lambda, 1)$ and pool over **$t$ at fixed $u$** using the $t$-independent deficit $y_j = 1 - Z_j(u) \in [0, 1)$ (with the additional deterministic clip $-x \le t^3$ since $a_j - a_k < 0$ for $k > j$).

On every selected rectangle (verified to satisfy $a_{\min} > b_{\max}$) with tangent code $r > 0$, $J_r = 2 p r$, $D_r = p r^2$, and nondecreasing loss $P(v) = \max(0, J_r + D_r v - n/v)$ for $v > 0$ ($0$ for $v \le 0$), every nonzero valid rank satisfies
$$w_j \;\ge\; J_r - D_r x - P(v), \qquad v = b - a(1 - y_j) \text{ (inside)}, \quad v = \min\{b - a(1 - y_j), t^3\} \text{ (outside)}.$$
Summing upper-rounded transverse numerator charges $\lceil 10^{16} w P(v^+) \rceil / (10^{16} c_d)$ across each fiber on the $441$-box deficit partition of $[0, 1]$ (requiring zero charge on the first box $[0, h_1]$) and upper-rounding $\widehat{m}_f \ge \max(0, \max_{l > 0}[U_{l, h}/l - k l/(1 - l)])$ to $10^{-14}$ bounds the integrated fiber penalty by $\widehat{m}_f y_j + k y_j^2/(1 - y_j)$. By convexity of $\phi(z) = (1 - z)^2/z = z^{-1} - 2 + z$ (so $\phi((X_j + t^3 Z_j(t))/T) \le [\phi(X_j) + t^3 \phi(Z_j(t))]/T$ inside) and $\mathbb{E}_\mu \phi(X) = \frac{d^2}{1 - d} + R$, each fiber of width $f$ contributes at least
$$f(J - G) + f(G - \widehat{m}_f) d - f k \left(\frac{d^2}{1 - d} + R\right),$$
with affine coefficients floored separately to $10^{-14}$ and rates $f k$ accumulated exactly.

### Sign-Fixed Reciprocal Tail ($u \ge V = 3$)
For every fixed $u \ge V = 3$ and $0 < t < 1$, eventual support $X_{\lfloor u j \rfloor} \ge m = 6/25$ forces $(a_{\lfloor u j \rfloor} - a_j - a_{\lfloor t j \rfloor})/(C j^3)$ to have lower limit at least $m u^3 - (1 + t^3) \ge 27 \cdot \frac{6}{25} - 2 = \frac{112}{25} > 0$, so the output is eventually strictly negative everywhere on $[V, S]$. By Section 2 and reciprocal Jensen on every compact truncation $3 \le u \le S$, the tail integral contributes at least $\frac{\lambda}{q}\int_3^S \int_0^1 \frac{dt\,du}{u^3 - 1 - t^3}$ before letting $S \to \infty$. Truncating the positive geometric series $u^{-3}(1 - (1 + t^3)/u^3)^{-1}$ at order $J = 4$ gives the exact rational tail term $T / (1 - d)$ with zero surplus rate expenditure:
$$T \;=\; \lambda \sum_{k=0}^4 \frac{\sum_{i=0}^k \binom{k}{i}/(3i + 1)}{(3k + 2) V^{3k + 2}} \;=\; \frac{262196280427}{60935025060000}.$$

---

## 5. Global Dual Tangent Certificate

For each active distributional allocation (`201` with menus `(4, 0)` and `200` with menus `(7, 0)`, each selecting `33,695` inside cells and `123,969` outside cells), both independent checkers verify that the aggregate rate $k_* = \sum f k$ satisfies $0 \le k_* \le K$ (`slack > 2.95e-7`), discard the nonnegative $(K - k_*) R$, substitute $-k_* d^2/(1 - d) = -k_*/(1 - d) + k_* + k_* d$, and divide by $1 + \lambda = \frac{269}{250}$ to obtain the normalized convex lower support
$$3 C \;\ge\; G(d) \;=\; \frac{P}{1 - d} + A + D d, \qquad (P, A, D) \;=\; \frac{(B + T - k_*,\, \alpha + k_*,\, \beta + k_*)}{269/250}, \quad P > 0.$$
At $x = \frac{6317}{100000} \in [0, 1)$, allocation `201`'s global tangent line has strictly negative slope $s_1 < 0$ while allocation `200`'s global tangent line has strictly positive slope $s_2 > 0$. Their convex combination with weights $\frac{s_2}{s_2 - s_1}, \frac{-s_1}{s_2 - s_1} > 0$ has **identically zero slope** across all $d \in [0, 1)$ and constant value strictly exceeding $F = \frac{20329}{10000}$ by the exact positive rational margin
$$\frac{26882246960609158086098697907924415195286287}{1085941759833820913911381761284914696800000000000} \;>\; 0.$$
Hence $3 c^{-3} \ge F$ for every $0 < c < L$; letting $c \uparrow L$ gives $L \le (3/F)^{1/3}$, and the exact integer check $F Q^3 - 3 = \frac{28231745403619}{80000000000000000} > 0$ establishes $L \le (3/F)^{1/3} < \frac{22771}{20000} = 1.13855$. $\square$

---

## 6. Reproduction
From the repository root (zero dependencies beyond Python 3 stdlib):
```bash
python3 verify_certificate.py
python3 audit_certificate.py
```
Both scripts exit `0` with empty `stderr` in ~15 seconds.
