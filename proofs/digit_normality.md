# Exponential digit-bias exclusion for finite integer B₃ sets (partial for Erdős #41)

Use `Erdos41.NtupleCondition A 3` from `formal-conjecture.lean`: equal sums of three entries give identical multisets, including repetitions. The rank marginal in `rank_law.md` is not a spatial density statement. The interval tests in `affine_scarcity.md` and `template_exclusion.md` ask for lower increments or upper discrepancy/energy; here we need neither and work even on one shell without a global lower envelope. `stationary_oscillation.md` supplies the tangent packing comparison in §5. This is a deterministic exclusion for *actual radix digits in actual integer coordinates*, not for arbitrary symbolic codes of a singular model.

## 1. Exact integer and cyclic sixth moments

Let \(B\subset\{0,\dots,q-1\}\) be a nonempty integer B₃ set, \(m=|B|\) and \(\nu=m^{-1}\sum_{x\in B}\delta_x\). For an integer sum \(s\) let \(r(s)\) count ordered triples. There are \(m\) multisets with all entries equal, \(m(m-1)\) with exactly two equal, and \(\binom m3\) with all distinct. Their multiplicities are respectively 1, 3 and 6. They have distinct integer sums, so

\[
 \sum_s r(s)^2=m+9m(m-1)+36\binom m3=6m^3-9m^2+4m.
\]

For \(u\in\mathbb Z/q\mathbb Z\) put \(r_q(u)=\sum_{s\equiv u}r(s)\). In \([0,3(q-1)]\) there are at most three integer lifts of each residue (also for \(q=1,2\)). Thus \(\sum_u r_q(u)^2\le 3\sum_s r(s)^2\). Define \(e(v)=\exp(2\pi i v)\) and \(\widehat\nu(k)=m^{-1}\sum_{x\in B}e(-kx/q)\). Orthogonality of the \(q\) characters gives exactly

\[
 \sum_{k\bmod q}|\widehat\nu(k)|^6
 =\frac q{m^6}\sum_{u\bmod q}r_q(u)^2
 \le \frac{3q}{m^6}(6m^3-9m^2+4m)\le \frac{18q}{m^3}. \tag{1}
\]

**Use (1) on the exceptional subset itself**, not on a possibly more numerous ambient set. Translating a set by an integer or selecting any subset preserves B₃. Every bound below holds for arbitrary such subsets; the empty case is automatic. Taking just the zero-frequency term of (1) gives \(m\le 18^{1/3}q^{1/3}\).

## 2. Separated Riesz products, with constants

Fix integers \(b\ge2,K\ge1\); set \(q=b^n\) with \(n\ge1\) and let \(h\) be the smallest positive integer with \(b^h>2K\). Use the index \(j\in\{0,\dots,n-1\}\) for the circle coordinate \(\{b^j x/q\}\), which starts at digit \(j+1\). Let \(J\) be a set of \(L>0\) such indices, initially with gaps at least \(h\) and \(j\le n-h\) for every \(j\in J\). Let \(g_j\) be real trigonometric polynomials on \(\mathbb R/\mathbb Z\), each of degree at most \(K\), Haar mean zero, and \(\|g_j\|_\infty\le1\). They may vary without any uniformity beyond these hypotheses.

**Frequency uniqueness, including the last position.** If two vectors in \(\{-K,\dots,K\}^J\) give equal residues \(\sum_j k_j b^j\bmod q\), take their first differing index \(j_0\). Divide the difference by \(b^{j_0}\). It is a multiple of \(b^{n-j_0}\), hence of \(b^h\), and all larger-position terms are divisible by \(b^h\). But the first nonzero coefficient difference has absolute value at most \(2K<b^h\), a contradiction. At most \(h-1\) indices of \(\{0,\ldots,n-1\}\) fail the terminal test (if \(n<h\), all are discarded). The terminal condition is real: at \(b=2,K=1,j=n-1\), the choices \(k=1,-1\) coincide modulo \(q\).

Put \(p=6/5\), \(0<t\le1/2\), and \(W(x)=\prod_{j\in J}(1+t g_j(b^j x/q))\). For a function on \(\mathbb Z/q\mathbb Z\), use inverse coefficients \(\widehat W(k)=q^{-1}\sum_x W(x)e(-kx/q)\), so \(W(x)=\sum_k\widehat W(k)e(kx/q)\). Write \(c_{j,k}\) for the ordinary circle coefficients of \(g_j\). Each frequency in the expansion arises once, so

\[
 \|\widehat W\|_p^p=\prod_{j\in J}(1+t^p\sum_{0<|k|\le K}|c_{j,k}|^p).
\]

By circle Parseval \(\sum_k|c_{j,k}|^2\le1\); finite-dimensional Hölder gives \(\sum_{k\ne0}|c_{j,k}|^p\le(2K)^{2/5}=:a_K\). Hence \(\log\|\widehat W\|_p\le (a_K/p)t^p L\le a_K t^p L\). For \(|u|\le1/2\), \(\log(1+u)\ge u-u^2\): the derivative of the difference is \(u(1+2u)/(1+u)\), with minimum attained at \(u=0\) for the difference itself. If \(\sum_jg_j(b^j x/q)\ge\epsilon L\) at each point of our exceptional subset, then \(\int W\,d\nu\ge\exp((t\epsilon-t^2)L)\). Fourier inversion followed by Hölder in counting measure and (1) gives

\[
 m\le18^{1/3}q^{1/3}\exp[-(\epsilon t-t^2-a_Kt^p)L]. \tag{2}
\]

For \(0<\epsilon\le1\), take \(t=(\epsilon/(4a_K))^5=\epsilon^5/[1024(2K)^2]\). Then \(a_Kt^p=\epsilon t/4\), \(t\le\epsilon/4\), and the rate is at least

\[
 \eta_K(\epsilon):=\frac{\epsilon^6}{2048(2K)^2}. \tag{3}
\]

The bound for a negative deviation uses \(-g_j\). A two-sided exception costs at most a factor 2 by taking a union. For a norm bound \(M>0\), divide the tests and threshold by \(M\); thresholds above the norm give empty events.

**Exact cosine version.** If \(g_j(y)=\cos(2\pi y+\theta_j)\) for any real phases, the exact \(p\)-norm is \((1+2^{-1/5}t^{6/5})^{L/p}\), independent of phases. Also concavity of \(u\mapsto\log(1+tu)\) on \([-1,1]\) puts its graph above its endpoint chord, so the pointwise lower logarithm is at least \(L[\frac12\log(1-t^2)+\frac\epsilon2\log((1+t)/(1-t))]\) for \(0<t<1\). Consequently an exact closed-form rate is

\[
 \frac12\log(1-t^2)+\frac\epsilon2\log\frac{1+t}{1-t}-\frac56\log(1+2^{-1/5}t^{6/5}). \tag{4}
\]

In particular \(t=(\epsilon/2)^5\le\epsilon/32\) yields rate at least \(\epsilon^6/128\): the lower logarithm is at least \(t\epsilon-t^2\) (use the chord at the endpoints and the same log inequality at both), and the cost is at most \(t^p=\epsilon t/2\). This includes consecutive positions for \(b\ge3\), and e.g. every other position for \(b=2\) with the stated trim.

**Arbitrary selected positions.** Before trimming let \(|J|=L\). If \(L\ge4h/\epsilon\), discard at most \(h-1\) terminal indices, leaving sum at least \(\epsilon L/2\) on the exceptional set. List the remaining positions in increasing order and partition by *rank* modulo \(h\). Each class has gaps at least \(h\) and length at least \(\lfloor(L-h+1)/h\rfloor\ge L/(2h)\). The weighted mean of the per-class averages is at least \(\epsilon/2\), so at least one class has deviation \(\epsilon/2\) (which class may depend on \(x\)). Apply (2) separately to each class-exception and sum. Thus for a general one-sided exception \(E\) and every integer B₃ set \(A\subset[0,q)\),

\[
 \boxed{|A\cap E|\le C_{K,b,\epsilon}\,q^{1/3}e^{-c_{K,b,\epsilon}L},\qquad
 c_{K,b,\epsilon}=\eta_K(\epsilon/2)/(2h),\quad
 C_{K,b,\epsilon}=18^{1/3}h\exp(4hc_{K,b,\epsilon}/\epsilon).} \tag{5}
\]

For smaller \(L\) the prefactor absorbs the loss by the first paragraph's universal bound. One can also split by ordinary index residues \(j\bmod h\): in the long case, classes of length below \(\epsilon L/(4h)\) contribute at most \(\epsilon L/4\) in total, so some class of at least that length has average at least \(\epsilon/4\). This gives the same qualitative statement; the rank-residue partition gives the better explicit rate in (5).

## 3. Fixed word frequencies, including endpoint cases

Write the \(n\)-digit base-\(b\) expansion of \(x\in[0,b^n)\cap\mathbb Z\) with leading zeros, and use the terminating expansion (not the version ending in infinitely many \(b-1\)'s) for \(x/b^n\). A word \(w\) of length \(r\), of numerical value \(v\), occurs at start \(j+1\), \(0\le j\le n-r\), exactly when

\[
 \{b^j x/q\}\in I_w=[v/b^r,(v+1)/b^r).
\]

This follows by taking the floor of \(b^r\{b^j x/q\}\), with modular reduction at 1. We allow different length-\(r\) words at different selected starts. The following pointwise construction avoids any need to assume zero exceptional mass at a lattice endpoint.

For an interval \(I=I_w\) on the circle, let \(f_+(y)=\max(0,1-\mathrm{dist}(y,\overline I)/\delta)\) and \(f_-(y)=\min(1,\mathrm{dist}(y,\mathbb T\setminus \mathrm{int}(I))/\delta)\). Then \(0\le f_-\le 1_I\le f_+\le1\), including at endpoints; they have Lipschitz constant \(1/\delta\) and the integral gaps are at most \(2\delta\) since only endpoint collars on the respective side can contribute. This also covers intervals with 0 as an endpoint. For an accuracy parameter \(0<\epsilon\le1\) choose \(\delta=\rho=\epsilon/16\), \(\alpha=\delta\rho/2\), \(N=\lceil8192/\epsilon^3\rceil\), and \(K=N-1\). The nonnegative Fejér kernel \(F_N(u)=N^{-1}|\sum_{k=0}^{N-1}e(ku)|^2\) has integral 1 and degree \(N-1\). For \(0<|u|\le1/2\), its geometric sum formula and \(|\sin(\pi u)|\ge2|u|\) give \(F_N(u)\le1/(4N u^2)\). Therefore

\[
 \|F_N*f_\pm-f_\pm\|_\infty\le\alpha/\delta+1/(2N\alpha)\le\rho.
\]

Here on the complement of the \(\alpha\)-arc the difference of two values of \(f_\pm\) is at most 1. Set \(P^+=F_N*f_++\rho\), \(P^-=F_N*f_--\rho\). Then \(P^-\le1_I\le P^+\) pointwise and their Haar integrals differ from \(|I|\) in the corresponding direction by at most \(2\delta+\rho\le\epsilon/4\). The centered polynomials \(P^+-\int P^+\) and \(\int P^--P^-\) have norm at most 1, since each convolution lies in \([0,1]\). An upward or downward word-count deviation by \(\epsilon L\) among \(L\) selected starts implies an upward polynomial deviation by at least \((3\epsilon/4)L\), so in particular one by \((\epsilon/2)L\).

Applying (5) with \(K=N-1\) and threshold \(\epsilon/2\) proves that the union of the two word-count exceptions contains at most \(2C_{K,b,\epsilon/2} b^{n/3}e^{-c_{K,b,\epsilon/2}L}\) B₃ points. The reference count for words of length \(r\) is \(Lb^{-r}\). The same construction covers unions of at most \(M\) digit cylinders at each position (different unions allowed): the collar length is bounded by \(2M\delta\), take \(\delta=\epsilon/(16M)\) and \(N=\lceil8192 M/\epsilon^3\rceil\), and compare against the sum of respective Haar lengths. In particular one can test position-dependent allowed subsets of single digits. No bare equidistribution claim concerning an unknown set is used.

## 4. Template exclusion and quantifiers

* In the full \(n\)-digit block, for each fixed \(r,\epsilon\) the set of integers for which **any** length-\(r\) word has empirical frequency off by at least \(\epsilon\) has at most \(C b^{n/3}e^{-cn}\) points in **every** integer B₃ set, by the finite union bound over \(b^r\) words, using \(L=n-r+1\) for \(n\ge r\). Constants can depend on \(b,r,\epsilon\). The same proof works on translated blocks in their integer translated coordinates, e.g. a shell of length \(b^n\).
* Suppose each of \(M_n\) templates is contained in its own exception, with uniform constants \(b,K,\epsilon\) for polynomial tests, or uniform bounds on the parameters of word/cylinder tests. Let the numbers of prescribed selected positions for these templates be at least \(L_n\). Arbitrary subsets of their union have at most \(C M_n b^{n/3}e^{-cL_n}\) B₃ points. This is \(o(b^{n/3})\) when \(cL_n-\log M_n\to\infty\), and exponentially small relative to \(b^{n/3}\) for \(L_n\ge\kappa n\) and \(\log M_n=o(n)\). Positions, polynomials, words, tables of allowed digits, and directions of bias may vary with template and depth. Different integer translations of blocks of length \(b^n\) are also allowed by translation invariance.
* For example, require each string to have its digits in prescribed proper subsets at a positive proportion of positions, with the subsets varying by position. The indicators of the allowed digits there have count \(L\) and total Haar mean at most \((1-1/b)L\); this is a fixed bias. A standard Cantor digit restriction is covered even when its candidate shell measure is singular and no uniform-discrepancy assumption like that in `template_exclusion.md` is available. Restrictions can even be confined to the last half of the digits, leaving the first half unconstrained, or be combined with independent restrictions on coarse intervals. The tests examine a growing number of digit positions, not a finite grid of spatial intervals.
* A finite family of deterministic tests is union-bounded, not an arbitrary position choice adapted to each point's digits. For instance the property of containing a positive fraction of zero digits is compatible with selecting only zero positions after reading the string. Also an exceptional mass lower bound or a fixed bias margin is required; merely being singular, or specifying an abstract digit code, does not give one.

A simple conditional liminf consequence: if all but \(o(b^{n/3})\) points of \(A\cap[0,b^n)\) are covered by such a subexponential family with \(L_n\ge\kappa n\) on an unbounded subsequence, then \(A(b^n)/b^{n/3}\to0\) on that subsequence (the endpoint adds at most one). Likewise on shells \([b^j,b^{j+1})\) one can use the \(b-1\) translates of length \(b^j\). If their combined counts are \(o(b^{j/3})\) on consecutive blocks of arbitrarily large lengths whose starting indices tend to infinity, uniformly in each such block, then evaluate at the right endpoints: the pre-block contribution is \(O(b^{-\ell/3})\) in normalized units for block length \(\ell\), and the sum of in-block contributions is bounded by the uniform error times a geometric series. Neither coverage hypothesis is forced by a cumulative lower envelope or by singularity of a stationary tangent. A single light shell does not suffice for a zero liminf.

## 5. All critical tangents are digit-normal, but this does not exclude the jittered model

There is an important distinction between the lattice theorem and its continuum consequence. In fact the packing inequalities of the existing relaxation **already imply** continuum digit-normality when combined with the Riesz-product test. Thus normality is not a new continuum assumption that contradicts that relaxation.

Here is a sufficient general condition. If \(\sigma\) is a compactly supported finite positive measure on the line with bounded density for its three-fold unsigned convolution, project \(\sigma\) onto \(\mathbb T\) by taking fractional parts. Convolution commutes with the projection; the compact support of the triple convolution bounds the number of lifts of each circle coordinate. Its projected density is therefore bounded, and by circle Parseval

\[
 \sum_{k\in\mathbb Z}|\widehat\sigma(k)|^6=\|d(\sigma_{\mathbb T}^{*3})/dy\|_2^2<\infty. \tag{6}
\]

The same holds if instead the three-fold **signed** convolution \(\sigma*\sigma*\check\sigma\) has bounded density: the modulus of the corresponding Fourier product is again \(|\widehat\sigma(k)|^3\). This property also applies to the pushforward of \(\sigma\) by any fixed nonsingular affine change, by the density transformation rule. It is sufficient in (6) to know summability on integer frequencies directly.

Now use the exact products above on \(\mathbb T\), without a terminal restriction: frequency uniqueness holds in \(\mathbb Z\) by reducing the least differing index modulo \(b^h\) after division, and Parseval and the approximation estimates are unchanged. Pairing a finite trigonometric sum against \(\sigma\) is exact, and \(\|\widehat\sigma\|_6\) bounds the Fourier side just as in (2). Positivity of \(W\) yields a bound on \(\sigma(E)\) by \(\|\widehat\sigma\|_6 e^{-\eta_K(\epsilon)L}\) in each separated test. Thus any of the word exceptions from §3 has exponentially small \(\sigma\)-mass as \(L\to\infty\), up to a constant depending on the fixed Fourier norm and the test parameters (same partition argument). Applying Borel–Cantelli to initial blocks, and intersecting over countably many bases, words and positive rational margins, shows that \(\sigma\)-almost every point is absolutely normal: its fractional part is normal in every integer base. The same bound gives the reference frequencies almost surely along each **fixed deterministic** infinite increasing sequence of starts, taking its first \(L\) starts when testing, and one can intersect over a countable prescribed family. This says nothing about independence or full entropy of a measure, nor about all affine changes simultaneously at a common full-measure set of points.

For clarity this applies to every individual subsequential critical tangent, not just an almost-everywhere stationary selection. Let \(\mu\) be a vague limit of \(X_i^{-1/3}\sum_{a\in A}\delta_{a/X_i}\) with \(X_i\to\infty\). The triple-sum interval bound gives \(\mu(I)\le(18|I|)^{1/3}\), hence no atoms. For a compact restriction \(\sigma=\mu|_{[0,R]}\), its signed convolution has density at most 2 by the oriented cap of `stationary_oscillation.md`; more directly, multiplying the unscaled ordered triple counts by \(X_i^{-1}\) yields the cap by a lattice Riemann sum, since after excluding equality diagonals each signed integer output has at most two ordered representations. Cancellations and the order diagonal together have \(O_R(X_i^{2/3})\) ordered triples, so cost \(O_R(X_i^{-1/3})\) against a bounded test. Restricted measures converge weakly since both endpoints are atomless, hence their products converge weakly (approximate continuous tests on the cube by finite sums of products). This proves the cap against every nonnegative compactly supported continuous test and therefore as measure domination. Alternatively the unsigned cap 6 follows by the same argument directly using all ordered triples. Apply (6) on each integer \(R\), then exhaust. No shrinking lattice window or passage of an \(X_i\)-dependent digit test through weak convergence occurs. No approximation of an arbitrary real \(X_i\) by a radix power is needed.

In `cantor_countermodel.md`, both three-fold convolutions of the full locally finite measure (and of each phase dilation) have bounded densities, so compact restrictions meet (6) by domination. In particular that model carries absolutely normal points almost surely for **every** fixed phase, even in its construction base \(B=2^{30}\). There is no contradiction: the code \(d_i\in[0,D)\) is **not** the base-\(B\) digit of the value at position \(i\). At depth \(j\), the old jitters contribute \(\sum_{i\le j}B^{j-i}u_{i,d_i}\) modulo one as well as the scaled tail; no general bound puts that old-jitter contribution near zero. Conversely, an unjittered genuinely missing-digit shell measure cannot have the required bounded triple convolution; (6) and normality would fail. The jittered construction is still a continuum countermodel, not evidence that a matching integer B₃ set exists. It is compatible with the normality and with the analogous exponential estimates for fixed continuum digit tests, but has not been shown to admit a discretization obeying all integer packing constraints. A zero-liminf contradiction would require an additional discrete reason forcing many persistent biases (or another incompatibility), not just singularity or small symbolic dimension.

## Verification scope

Run `python3 verify_digit_normality.py` with no arguments. The script exhausts all nonempty subsets for \(q=1,\dots,13\), independently verifies cyclic energy and permutation-type arithmetic, enumerates frequency vectors including explicit aliasing controls, checks exact rational Riesz coefficient powers and rational constant inequalities, and tests digit endpoints. Numerical DFT/product evaluations are cross-checks only. The written argument proves the general statements; the script is not an Erdős #41 certificate. The shared `verify_certificate.py` is unchanged.
