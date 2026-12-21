# Absolute continuity of harmonic rank laws for cubic-growth B₃ sets

**Conditional structural theorem for Erdős #41.** Let \(A\) be an infinite B₃ set and let \(a_1<a_2<\cdots\) enumerate its positive elements. Suppose \(a_n=O(n^3)\). Put \(b_n=a_n/n^3\), \(H_M=\sum_{n=1}^M1/n\), and

\[
 \nu_M=H_M^{-1}\sum_{n=1}^M n^{-1}\delta_{b_n}.
\]

Every weak subsequential limit \(\nu\) of \(\nu_M\) is absolutely continuous with respect to Lebesgue measure. In fact the law of \(\log b\) under \(\nu\) has a lower semicontinuous density version given by an expected downward crossing count. The proof does not establish nonexistence of the assumed set, or settle Erdős #41.

## 1. Compact stationary rank profiles

Use the B₃ convention of `formal-conjecture.lean`: sums of three entries identify their multiset, including repetitions. Deleting 0 preserves this hypothesis. The \(\binom{m+2}{3}\) unordered triple sums from \(m\) entries of an interval of length \(d\) take distinct integer values in an interval of length \(3d\). Thus \(m^3\le18d+6\). Applied to the first \(n\) positive entries, in the interval \([1,a_n]\), this implies

\[
 c_0 n^3\le a_n\le C n^3,\qquad c_0=1/18,                         \tag{1}
\]

where \(C\) is enlarged to cover the initial entries. Set \(a_0=0\) only for the floor convention. For real \(R>0\) define \(q_R(t)=a_{\lfloor Rt\rfloor}/R^3\), \(t>0\). These functions are nondecreasing, nonnegative, and bounded above by \(Ct^3\). Work in the space \(K\) of nondecreasing functions with these bounds, taking right-continuous representatives, with the topology of \(L^1_{\rm loc}(0,\infty)\). This is compact metrizable: a diagonal subsequence at rational arguments yields a monotone limit, convergence at every continuity point of the limit follows by squeezing between rationals, and dominated convergence gives local \(L^1\) convergence. Conversely local \(L^1\) convergence implies convergence at continuity points of the limit by monotone squeezing with local interval averages. Right-continuous representatives are unique; evaluation \((q,t)\mapsto q(t)\) is jointly Borel, for example by taking right interval averages over \([t,t+1/k]\) and passing to the limit. Those averages are jointly continuous in \((q,t)\) on \(K\times(0,\infty)\) using local \(L^1\) convergence and the local bounds. In particular \(R\mapsto q_R\) is Borel (it is locally continuous in the stated topology by dominated convergence away from the countable cell endpoints at each fixed \(R\)).

Let \(T\) be the intersection of the closures in \(K\) of \(\{q_R:R\ge e^n\}\) for integers \(n\ge0\). Each element is a limit of profiles with \(R\to\infty\), by metrizability. Every \(q\in T\) satisfies \(c_0t^3\le q(t)\le Ct^3\), first at continuity points by (1) and then everywhere by right continuity. On \(K\) the maps

\[
 \mathcal S_r q(t)=r^{-3}q(rt),\qquad r>0,
\]

are continuous and satisfy \(\mathcal S_r q_R=q_{rR}\); they preserve \(T\). Fix any subsequence \(M\to\infty\) along which \(\nu_M\to\nu\). With \(L_M=\log(M+1)\), extract a further subsequence such that

\[
 P_M = L_M^{-1}\int_0^{L_M}\delta_{q_{e^u}}\,du\ \longrightarrow\ P
\]

weakly on \(K\). Compactness of probabilities on a compact metric space gives the extraction. For any fixed tail, the log average has at most \(n/L_M\) outside its closure, so the closed-set portmanteau inequality gives \(P(T)=1\). For each \(r>0\), \(\mathcal S_r\) shifts the averaging interval by \(\log r\). For bounded continuous tests the error is at most \(2|\log r|\) times the supremum norm divided by \(L_M\). Continuity gives \((\mathcal S_r)_*P=P\). This is stationarity of the full random profile, not independence of any ranks.

## 2. Lattice packing in value space

For \(q\in T\), define the locally finite measure \(\mu_q=q_*dt\) on \([0,\infty)\), the image of Lebesgue measure in the rank variable \(t>0\). In particular

\[
 \mu_q([0,z])\ge(z/C)^{1/3}\quad(z>0).                              \tag{2}
\]

For convergence \(q_{R_i}\to q\) with \(R_i\to\infty\), the corresponding pushforwards converge vaguely: (1) gives \(q_{R_i}(t)\ge c_0(\max(t-1/R_i,0))^3\), so a compactly supported value test only uses a bounded rank interval uniformly for large \(i\). Almost everywhere convergence and dominated convergence apply there. The exact rank-cell identity is

\[
 (q_R)_*dt=R^{-1}\delta_0+\mu_R,\qquad
 \mu_R=R^{-1}\sum_{a\in A\setminus\{0\}}\delta_{a/R^3}.             \tag{3}
\]

The interval count gives \(\mu_R(I)\le(18|I|+6/R^3)^{1/3}\). For a compact interval \(I\), test with a continuous majorant supported in an interval longer by at most \(2\epsilon\), then let \(\epsilon\downarrow0\); this gives \(\mu_q(I)\le(18|I|)^{1/3}\). In particular \(\mu_q\) has no atoms, including at zero. Compact interval restrictions of \(\mu_R\) therefore converge weakly along the same sequence. Also the map \(q\mapsto\mu_q\) is vaguely continuous on \(T\) by the uniform rank cutoff from (1).

Write \(F(s,y,x)=s+y-x\). For entries in \(A\), require \(s<y\) and \(x\notin\{s,y\}\). The map \(F\) is injective: equality of two outputs gives \(\{s,y,x'\}=\{s',y',x\}\) as multisets. If \(x\ne x'\), the left multiset cannot contain \(x\), a contradiction. Cancel the negative rank's value and use the order of the positive pair. The images can be negative or zero. This is one shared packing bound, even for triples selected from a union of different shells.

On a fixed cube \([0,B]^3\), test the reduced ordered triples in \(\mu_R^{\otimes3}\) by \(\phi(F)\) with \(\phi\) continuous, compactly supported and nonnegative. The bound is \(R^{-3}\sum_{z\in\mathbb Z}\phi(z/R^3)\), which tends to \(\int\phi\). The two omitted diagonals \(x=s,x=y\) contribute at most \(2\|\phi\|_\infty R^{-3}\#\{a\le BR^3\}^2=O_B(R^{-1})\). Products of the restricted measures converge weakly on the cube (first test finite sums of products of continuous functions, then approximate arbitrary continuous tests). The boundary \(s=y\) is null for \(\mu_q^{\otimes3}\) by atomlessness. Therefore the inequality passes to the tangent, first with continuous tests on the output and then as measure domination by regularity. Letting \(B\to\infty\) gives

\[
 F_*\big(\mu_q^{\otimes3}|_{\{s<y\}}\big)\le dz,                    \tag{4}
\]

on the whole nonnegative input octant. Restricting to any Borel subdomain preserves this bound.

## 3. Stationary reciprocal energy forces singularity

Use the shell \(D=\{s,y,x\ge0:\ s<y,\ 1\le\max(s,y,x)<2\}\) and write

\[
 Q_h(\mu)=h^{-1}\mu^{\otimes3}(D\cap\{|F|\le h\}).
\]

These are Borel as functions of the profile on \(T\) (one can integrate the jointly Borel indicators on a uniformly bounded rank cube). The dilates \(2^j D\) are disjoint. The exact scaling for rank pushforwards is

\[
 \mu_{\mathcal S_r q}(E)=r^{-1}\mu_q(r^3 E).
\]

Thus for \(d=2^j\),

\[
 \mu_q^{\otimes3}(dD\cap\{|F|\le1\})
    =d\,\mu_{\mathcal S_{d^{1/3}}q}^{\otimes3}(D\cap\{|F|\le1/d\})
    =Q_{1/d}(\mu_{\mathcal S_{d^{1/3}}q}).
\]

Apply (4) at the common output window \([-1,1]\), take expectations, and use stationarity and monotone convergence to get

\[
 \sum_{j\ge0}\mathbb E_P Q_{2^{-j}}\le2.                            \tag{5}
\]

In particular the series is finite almost surely. The plane \(F=0\) has zero product mass by (4) (or by atomlessness and Fubini in \(x\)). On \(2^{-j-1}<|F|\le2^{-j}\), the reciprocal is at most \(2\cdot2^j\), so \(\int_D |F|^{-1}\,d\mu_q^{\otimes3}\) is finite almost surely, with expectation at most \(4+\sup_{q\in T}\mu_q([0,2])^3\). This conclusion is for the stationary law; it is not asserted for arbitrary individual orbit tangents.

Here is why finite energy on \(D\) excludes any positive absolutely continuous component on \((1,2)\), with no assumption about the shape of its support. If such a component exists, there are \(1<a<b<2\), \(\gamma>0\), and a measurable \(E\subset[a,b]\) of positive Lebesgue measure with \(\mu_q\ge\gamma 1_E\,dz\). Choose them by restricting to an interior closed interval and then to a positive superlevel of the component's density. The autocorrelation

\[
 K_E(v)=\int_{\mathbb R}1_E(y)1_E(y+v)\,dy
\]

is at least \(|E|/2\) for \(|v|\le\eta\) for some \(\eta>0\), since translation is continuous in \(L^1\). This continuity follows, for example, by approximating \(1_E\) in \(L^1\) by continuous compactly supported functions. Pick \(0<\sigma<\min(1,\eta/2)\). By (2) and atomlessness, \(\mu_q((0,\sigma])>0\). For \(0<s\le\sigma\), pairs \(y,x\in E\) lie with \(s\) in \(D\). Restrict to the absolutely continuous submeasure in both these coordinates and substitute \(v=x-y\). The reciprocal integral in \((y,x)\) is bounded below by

\[
 \gamma^2\int_{-\eta}^{\eta}\frac{K_E(v)}{|s-v|}\,dv=+\infty.
\]

Tonelli and the positive mass of small \(s\) contradict finite energy. Equivalently, the strip \(|s-v|\le h\) gives a uniform positive lower bound on \(Q_h\) for \(0<h\le\eta/2\). This use of small summands does not require lower bounds for arbitrary short intervals in the support of \(\mu_q\).

Intersect the full-probability finite-energy events for the countable set of rescaled profiles \(\mathcal S_{2^{k/3}}q\), \(k\in\mathbb Z\). Stationarity makes this intersection full. Their value measures have no absolutely continuous part on \((1,2)\), so \(\mu_q\) has no absolutely continuous part on any \((2^k,2^{k+1})\). The remaining endpoints and 0 are atomless. By locally finite Lebesgue decomposition, \(\mu_q\) is singular on the whole half-line, for \(P\)-almost every profile.

## 4. Inverse-null lemma and identification of the marginal

**Inverse-null lemma.** For a real-valued function \(w\) on an interval, the preimage of any Lebesgue-null set, restricted to points where \(w\) is differentiable with finite nonzero derivative, is null. Indeed, for integers \(m,k\ge1\) take the subset of those points \(t\) satisfying

\[
 |w(v)-w(t)|\ge m^{-1}|v-t|\qquad(0<|v-t|<1/k)
\]

for all nearby \(v\) in the domain. Differentiability and nonzero derivative put each qualified \(t\) in some such subset. Split each subset over a countable interval cover of diameter less than \(1/k\). Within each piece the map is injective with an \(m\)-Lipschitz inverse on its image. Lipschitz maps on arbitrary subsets of the line send sets of outer measure zero to sets of outer measure zero: intersect an interval cover with the domain of the map and use the diameter bound on each image. Countable union proves the lemma without requiring that the pieces be measurable.

For a profile with singular \(\mu_q\), choose a Borel Lebesgue-null carrier \(N\) of \(\mu_q\). Almost every rank maps under \(q\) into \(N\). Monotonicity gives a finite derivative almost everywhere. By the inverse-null lemma the ranks in \(q^{-1}(N)\) with nonzero derivative are null. Therefore \(q'=0\) almost everywhere. This argument allows both jumps and singular continuous variation in \(q\). Now let \(f_q(t)=q(t)/t^3\). At almost every \(t>0\),

\[
 f_q'(t)=-3q(t)/t^4<0.                                             \tag{6}
\]

Another application of the inverse-null lemma shows that \(f_q^{-1}(N')\) is null for every Lebesgue-null \(N'\). In particular the conditional law of \(f_q(t)\) for \(dt/t\) normalized on any bounded rank interval away from zero is absolutely continuous. This individual statement is about almost every selected stationary profile, not about the deterministic finite profiles \(q_R\) or all tangents.

To identify the harmonic law, fix any continuous \(\phi\) on \([0,C]\) and put \(L>0\). The functional

\[
 \Psi(q)=L^{-1}\int_1^{e^L}\phi(q(t)/t^3)\,dt/t
\]

is bounded continuous on \(K\) by convergence at continuity points and dominated convergence. For random \(q\) under \(P\), stationarity gives \(f_q(t)=(\mathcal S_t q)(1)\) with the same law as \(q(1)\), for each fixed \(t>0\). Fubini gives \(\mathbb E_P\Psi=\mathbb E_P\phi(q(1))\). Similarly, on the finite orbit \(\phi(f_{q_{e^u}}(t))=\phi(q_{e^{u+\log t}}(1))\). Averaging over \(0\le u\le L_M\), shifting by \(\log t\in[0,L]\) costs at most \(2L\|\phi\|_\infty/L_M\), uniformly in \(t\). Hence \(P_M\Psi\) differs by \(o(1)\) from \(L_M^{-1}\int_1^{M+1}\phi(a_{\lfloor R\rfloor}/R^3)\,dR/R\).

On \([n,n+1)\), \(0\le b_n-a_n/R^3\le 3C/n\). The log-cell weight \(\log(1+1/n)\) differs from \(1/n\) by an amount in \([0,1/(2n^2)]\) when subtracted from \(1/n\), by integrating \(1-x\le (1+x)^{-1}\le1\) on \([0,1/n]\). Uniform continuity of \(\phi\), then splitting into finitely many early cells and the uniformly small late errors, makes the total normalized test error \(o(1)\); also \(H_M=L_M+O(1)\). Thus \(P_M\Psi\to\nu\phi\), and bounded continuity of \(\Psi\) gives \(\nu\phi=P\Psi\). We have identified \(\nu\) as the annealed law obtained by drawing \(q\sim P\) and independently drawing \(t\) with probability law \(L^{-1}dt/t\) on \([1,e^L]\). For any Borel null set its conditional probability is zero almost surely by (6) and the inverse-null lemma, so Fubini proves \(\nu\ll dz\). The argument uses the stationary representation, not closure of absolute continuity under weak limits.

## 5. Downward crossings give a density formula

For \(q\) in the full-probability class in §4 put \(g_q(u)=\log(q(e^u)/e^{3u})\), \(0\le u\le L\). This is \(H_q(u)-3u\), where \(H_q(u)=\log q(e^u)\) is nondecreasing and right-continuous. By (6) or the chain rule with \(q'=0\), \(g_q'(u)=-3\) almost everywhere (the change of variable preserves null sets on this compact interval). For the dyadic grid \(u_i=iL/2^n\) let

\[
 N_n(q,z)=\sum_{i=0}^{2^n-1}1_{\{g_q(u_{i+1})\le z<g_q(u_i)\}}.
\]

For a single cell, if its endpoints give a downward crossing, at least one half-cell still gives that crossing after a midpoint is inserted: either its value is \(\le z\) or it is \(>z\). Thus \(N_n\) increases to \(N^-(q,z)\), possibly infinite at some levels. For any bounded nonnegative continuous \(\varphi\) on the level range, \(\int\varphi(z)N_n(q,z)\,dz\) is the sum over cells of the integral of \(\varphi\) over the downward span of that cell. Represent this sum as a time integral by giving each cell a constant value equal to its span integral divided by cell length. These constants are at most \(3\|\varphi\|_\infty\), because \((g_q(v)-g_q(w))_+\le3(w-v)\) for \(v<w\). For any differentiability point \(u\) off the countable dyadic grid endpoints, the enclosing cell \([v,w]\) shrinks to \(u\); differentiability gives

\[
 g_q(v)-g_q(w)=3(w-v)+o(w-v).
\]

Indeed the two linear approximation errors are \(o(|v-u|)\) and \(o(|w-u|)\), with \(|v-u|+|w-u|=w-v\). Both endpoint values tend to \(g_q(u)\). The cell constants therefore tend to \(3\varphi(g_q(u))\). Dominated convergence in time and monotone convergence in level give

\[
 \int\varphi(z)N^-(q,z)\,dz=3\int_0^L\varphi(g_q(u))\,du.
\]

Consequently the conditional log-law has density \(N^-(q,z)/(3L)\), and the harmonic law has density, for \(b>0\),

\[
 \boxed{\displaystyle \frac{\mathbb E_P N^-(q,\log b)}{3L\,b}.}
\]

The expected count is a stationary representation of the density, not an assertion that individual profiles share the same count or that the density is bounded.

There is a lower semicontinuous version: replace the half-open spans at each grid by open spans and use the supremum over the grids. For each profile this gives the same count outside the countable set of endpoint values from all grids. Joint measurability and Fubini give the same density almost everywhere after expectation. The open-span counts are lower semicontinuous in \(z\) for fixed \(q\), as is their supremum; expectation preserves lower semicontinuity by Fatou. The log-law therefore gives full mass to an open positivity set, a countable union of intervals, and on a neighborhood of each point of that set the density is bounded below by some positive constant. In particular there is a nontrivial interval with a positive density lower bound. This does not imply that the support is a single interval or that the density is bounded above.

**Qualitative uniform anti-concentration.** For fixed global \(C\) in (1), one also has

\[
 \lim_{\epsilon\downarrow0}\limsup_{M\to\infty}
   \sup_A\sup_{x\in\mathbb R}\nu_{A,M}([x-\epsilon,x+\epsilon])=0,    \tag{7}
\]

with \(A\) ranging over the class in the theorem obeying that ceiling (take the supremum to be zero for an empty class). The proof above works for a sequence of different sets \(A_i\) with the same global ceiling and cutoffs \(M_i\to\infty\): use the same \(K\), with \(T\) the intersection of closed tails of profiles over all sets and all \(R\ge e^n\). Each member is now a limit along possibly different sets and \(R_i\to\infty\); the lattice estimates and rank cutoffs in §2 are uniform and unchanged. Each empirical averaging interval still shifts within the same set, with the same endpoint error. The rank-cell comparison is also uniform for each fixed test. Therefore all weak limits of these varying-set harmonic laws are absolutely continuous. If (7) fails, extract weak limits along a sequence with \(\epsilon_i\downarrow0\), \(M_i\to\infty\), and masses bounded below on the small intervals. Their centers have a convergent subsequence by the bounded support, and the portmanteau closed-set bound at each fixed neighborhood of the limit center would give a positive atom there. This proves (7) but supplies no explicit modulus.

## Verification scope

`python3 rank_law_verify.py` performs exact finite checks of the lattice pooling, rank-cell and shell scaling factors, reciprocal dyadic bound, and downcrossing refinement and span identities. `rank_law_finite.lean` separately kernel-checks finite inequalities used in the proof (only standard axioms). Neither check substitutes for §§1–5, and neither is a certificate settling Erdős #41. No incumbent numerical proof or checker was changed.
