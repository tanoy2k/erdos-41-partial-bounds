# Hereditary plateau exclusion and gap condensation — PARTIAL on Erdős #41

Let \(A\subset\mathbb Z_{>0}\) be \(B_3\): equal sums of three entries identify their multiset, with repetitions allowed. Assume \(A(N)=\#(A\cap[1,N])\ge cN^{1/3}\) for every integer \(N\ge N_0\ge1\), where \(c>0\). A positive liminf in `formal-conjecture.lean` gives this hypothesis (delete 0 if needed). Use \(X_j=2^j\), \(S_j=A\cap[X_j,2X_j)\), and \(m_j=|S_j|\). An interval of length \(v\) with \(m\) points has \(\binom{m+2}{3}\) distinct integer triple sums in an interval of length \(3v\). Thus \(m^3\le18v+6\), and \(m_j\le3X_j^{1/3}\), \(A(X_j-1)\le3X_j^{1/3}\). Nothing here assumes a lower bound for individual dyadic increments. The proof works in discrete value space, not through a harmonic rank marginal, affine lower bounds, or a tangent law.

## 1. Hereditary finite plateau theorem

For each \(j\), choose **any** \(U_j\subseteq S_j\) (including empty), and put \(m=|U_j|\). At depth \(k\le j\) partition the shell into \(2^k\) half-open cells of length \(X_j2^{-k}\); write \(n_C=|U_j\cap C|\). When \(m>0\) let \(E_j^U(k)=2^k\sum_C n_C^2/m^2\). For parameters \(\delta>0\), \(T\ge1\), \(\rho>0\), set

\[
 (17/16)^M>T,\ M\in\mathbb N_{>0},\quad d_0=0,\quad
 d_{i+1}=d_i+\left\lceil\frac{32}{\rho c\delta^2}2^{d_i/3}\right\rceil\quad(0\le i<M),\qquad D=d_M.
\]

Take any integer \(J\) with \(J\ge D+3\), \(2^{J-D-3}\ge N_0\), \(\delta2^{J/3}\ge4\,2^D\). Then for every integer start \(b\ge J\) and every integer \(N\ge1\), independently of the selection,

\[
 \#\{j\in[b,b+N): |U_j|\ge\delta X_j^{1/3},\ E_j^U(D)\le T\}\le\rho(N+D-1). \tag{1}
\]

If \(T<1\), there are no eligible indices at any allowed depth. The bound also holds for the event that there **exists** such a selection in the shell: choose one witness in each eligible shell of the window. In particular the selection can depend on \(D\), the window, or on successors in all of \(A\).

**Proof.** Normalize each shell by \(v\mapsto(v-X_j)/X_j\). On a depth-\(k\) cell let the histogram \(f_k\) equal \(2^k n_C/m\), and extend by zero on the line. It is nonnegative with integral 1, and \(\|f_k\|_2^2=E_j^U(k)\). The depth-\(d\) average of \(f_k\) is \(f_d\) for \(k\ge d\), so orthogonality gives \(\|f_k-f_d\|_2^2=E_j^U(k)-E_j^U(d)\). Since \(E_j^U(0)=1\) and the terminal energy is at most \(T\), some band \([d,e]=[d_i,d_{i+1}]\) has \(E_j^U(e)\le(17/16)E_j^U(d)\); otherwise multiply the strict growth inequalities.

Use the **whole** prefix \(P=A\cap[1,2^{j-d-3}]\). For \(s\in P\), put \(u=s/X_j\), \(\tau_u f(v)=f(v+u)\). The same-cell overlaps yield \(\langle f_d,\tau_u f_d\rangle\ge(1-2^du)E_j^U(d)\ge7E_j^U(d)/8\), including the outer cells by zero extension. Thus \(\|f_d-\tau_u f_d\|_2^2\le E_j^U(d)/4\). For every \(d\le k<e\), the squared triangle inequality and translation isometry give

\[
 \|f_k-\tau_u f_k\|_2^2\le 2\|f_d-\tau_u f_d\|_2^2+8\|f_k-f_d\|_2^2\le E_j^U(d),
 \qquad \langle f_k,\tau_u f_k\rangle\ge E_j^U(d)/2\ge1/2.
\]

For \(X=X_j\), set \(H=2^{j-k+1}\), \(\ell=2^{-k}=H/(2X)\). Multiply the correlation by \(m^2\ell\) to get a sum of \(n_Cn_{C'}\) weighted by \(|C\cap(C'-u)|/\ell\in[0,1]\) in normalized coordinates. If the overlap is positive, a witness in it shows every pair \((y,x)\) from those two cells satisfies \(|s+y-x|<2\ell X=H\), as each differs from its respective witness by strictly less than a cell length. Thus at least \(Hm^2/(4X)\) ordered pairs satisfy this bound. Since \(s<X\le x,y\), we have \(s<y\) and \(x\ne s\). Subtract at most \(m\) pairs with \(x=y\); our hypotheses imply \(Hm/X=2^{1-k}m\ge8\). At least \(Hm^2/(8X)\) pairs remain per \(s\). The prefix size is at least \(c2^{(j-d-3)/3}\), so the reduced triples numbered at this depth, divided by \(H\), contribute at least \(w_d=(c\delta^2/16)2^{-d/3}\).

For reduced triples (\(s<y\), \(x\notin\{s,y\}\)) the output \(s+y-x\) is injective: on equality use \(B_3\) on \(\{s,y,x'\}=\{s',y',x\}\). If \(x\ne x'\), the left cannot contain \(x\), so cancel \(x=x'\) and order the two positives. Assign one successful band to each eligible shell. Send its charge \(w_d\) at each depth \(d\le k<e\) to row \(r=j-k\). All triples in a row use the same \(H=2^{r+1}\) and are disjoint between shells (by their \(y\)-coordinate); a shell occurs at most once per row. The open integer output window has \(2H-1\) sites, so total charge per row is at most 2. Each shell sends at least \((e-d)w_d\ge2/\rho\); there are at most \(N+D-1\) rows. This proves (1). No disjointness between rows is needed.

## 2. Gap condensation in finite windows

Let \(a^+=\min(A\cap(a,\infty))\), which exists by the envelope, and \(g(a)=a^+-a\). For \(t>0\) select \(U_j(t)=\{a\in S_j:g(a)\ge tX_j^{2/3}\}\), allowing the last point of a nonempty shell. If \(a<a'\) are both selected, then \(a'\ge a^+\) and \(a'-a\ge tX_j^{2/3}\). An interval of length \(X_j2^{-D}\) has at most \(1+t^{-1}2^{-D}X_j^{1/3}\) selected points (indeed the bound is strict for a nonempty half-open cell). Using \(\sum n_C^2\le (\max_C n_C)\sum n_C\), on an eligible shell,

\[
 E_j^{U(t)}(D)\le\frac{t^{-1}+2^D/X_j^{1/3}}{\delta}.
\]

Given \(t,\delta,\epsilon>0\), take \(T=\max(1,(t^{-1}+1)/\delta)\), \(\rho=\epsilon/2\) in §1, and enlarge \(J\) by requiring \(J\ge3D\). This is a depth-independent energy ceiling once \(j\ge J\). Every window \([b,b+N)\) with \(b\ge J\), \(N\ge\max(1,D-1)\) contains at most \(\epsilon N\) indices with \(|U_j(t)|\ge\delta X_j^{1/3}\). For arbitrary nonnegative starts use \(J+\rho(N+D-1)\) for the count, by dropping the initial indices. In particular the set of indices in the question has upper Banach density zero (limsup as window length tends to infinity of the supremum over starts of the frequency).

## 3. Logarithmic gap laws, moments, and escape of length

Define the finite shell laws and window average

\[
 \nu_j=X_j^{-1/3}\sum_{a\in S_j}\delta_{g(a)/X_j^{2/3}},\qquad
 \bar\nu_{b,N}=N^{-1}\sum_{b\le j<b+N}\nu_j.
\]

The shell masses are at most 3, including empty shells with the zero measure. For every fixed \(t>0\) and every desired tail bound \(\zeta>0\), apply §2 with \(\delta=\zeta/2,\ \epsilon=\zeta/6\). On its windows, \(\bar\nu_{b,N}([t,\infty))\le\delta+3\epsilon=\zeta\). The average is logarithmic in physical scale: each shell occupies the same log length. For true probability normalization there is a positive denominator on long windows. In detail, choose an integer \(L\ge1\) with \(c2^{(L-1)/3}\ge6\) and put \(\beta=(c/2)2^{-1/3}(2^{1/3}-1)\). For a block of length \(L\), \(X=2^b\), \(Y=2^{b+L}\), \(Y/2\ge N_0\), its count is at least \(A(Y/2)-A(X-1)\ge(c/2)(Y/2)^{1/3}\). If each shell had \(m_j<\beta X_j^{1/3}\), the count would be less than \(\beta(Y^{1/3}-X^{1/3})/(2^{1/3}-1)<(c/2)(Y/2)^{1/3}\). Thus there are at least \(\lfloor N/L\rfloor\) such heavy shells in every sufficiently late window, and \(\bar\nu_{b,N}([0,\infty))\ge\beta/(2L)\) for \(N\ge2L\). Split any bounded continuous test at a small \(t\) to conclude that the probability normalization converges weakly to \(\delta_0\), uniformly as window length tends to infinity (including arbitrary nonnegative starts, by discarding finitely many terms). The same tail conclusion holds on heavy shells with each nonempty heavy shell weighted equally, or for all shells weighted equally **with an absolute mass** as above; we do not deduce the unweighted mean of the *within-shell fractions* on arbitrarily light shells. Weighting individual points by \(a^{-1/3}\) instead of \(X_j^{-1/3}\), or normalizing gaps by \(a^{2/3}\), also gives the probability conclusion by the fixed factor comparability on the shell. With the envelope and integer count upper bound, \(1/n\) for the \(n\)-th element is comparable to \(a_n^{-1/3}\), and \(n^2\) is comparable to \(a_n^{2/3}\), so the conclusion holds also with harmonic rank weights and gap scale \(n^2\). Passing to non-dyadic physical or rank endpoints drops at most two partial shell contributions, bounded by a constant before normalization; the denominator grows by the heavy-shell estimate. These weight comparisons do not use a joint density assertion.

For interior gaps (both endpoints in the shell), the sum of lengths telescopes to at most \(X_j\), so the interior part \(\nu_j^{\rm int}\) has first moment at most 1. For its window average, Hölder gives, for \(0<p<1\),

\[
 \int z^p\,d\bar\nu_{b,N}^{\rm int}\le3t^p+
 \big(\bar\nu_{b,N}([t,\infty))\big)^{1-p}. \tag{2}
\]

Here the first moment on the upper tail is at most 1, and the bound is also valid when the tail is empty. For the boundary correction, fix an integer \(R>2\) with \(cR^{1/3}>3\,2^{1/3}\). Whenever \(RX_j\ge N_0\), \(A(RX_j)>A(2X_j-1)\), so the successor of the last shell point is at most \(RX_j\). There is at most one such boundary term per shell (none if empty); its \(p\)-moment is at most \(R^p 2^{-(1-p)j/3}\). This estimate does **not** charge its length to the interior telescope. For a desired moment error \(\theta>0\), take \(t=(\theta/9)^{1/p}\), \(\zeta=(\theta/3)^{1/(1-p)}\), use the §2 parameters above for \(\zeta\), and additionally require \(R2^J\ge N_0\), \(R^p 2^{-(1-p)J/3}\le\theta/3\). Then the full average \(p\)-moment is at most \(\theta\) on those windows. Finite early contributions divided by \(N\) do not affect uniform long-window limits. Dividing by the lower bound on mass gives vanishing probability moments; the comparable weights and gap normalizations just described preserve this. By Markov, on all but any prescribed fraction of indices the unnormalized moment is arbitrarily small, with the fraction and error obtained by multiplying them to set \(\theta\); on heavy shells divide also by the heaviness threshold to get a probability moment bound.

The endpoint \(p=1\) is different, even for **interior** gaps. On a \(\beta\)-heavy shell with \(\beta^3 X_j\ge12\), the diameter of its points is at least \((m_j^3-6)/18\ge\beta^3X_j/36\) by the interval bound. Its interior first moment is at least \(\beta^3/36\). Thus in sufficiently late windows of length \(N\ge 2L\), the interior first moment is at least \(\beta^3/(72L)\), and at most 1. The full first moment is bounded above by \(1+R\) on late windows. For each fixed \(K>0\), the interior contribution at \(z\le K\) vanishes by (2) and \(z\le K^{1-p}z^p\) there. Consequently a uniformly positive amount of length escapes to arbitrarily large normalized gaps, already among interior gaps. For \(p>1\) the interior averaged \(p\)-moment tends to infinity uniformly on long windows: the portion above \(K\) is at least \(K^{p-1}\) times the escaping first moment. These are deductions under the positive-envelope hypothesis, not a contradiction to it.

## 4. Almost all normalized shell mass in small length, at a common depth

Given \(\delta,\eta,\epsilon>0\), choose \(L_*>0\) with \(3/L_*\le\eta\) and take \(T=\max(1,(L_*+1)/\delta)\), \(\rho=\epsilon/2\) in §1, again requiring \(J\ge3D\). At that single depth \(D\), put \(q_j=\lceil L_*2^{-D}X_j^{1/3}\rceil\). From each cell with \(n_C=|S_j\cap C|\), retain exactly \(\min(n_C,q_j)\) arbitrary points, forming \(V_j\). If \(|V_j|\ge\delta X_j^{1/3}\), its energy is at most

\[
 \frac{2^D q_j}{|V_j|}\le\frac{L_*+2^D/X_j^{1/3}}{\delta}\le T.
\]

By heredity, except on at most \(\epsilon N\) indices of each window \(b\ge J,\ N\ge\max(1,D-1)\), the retained mass is less than \(\delta X_j^{1/3}\). Cover by the union of all overloaded cells \(n_C>q_j\). There are at most \(m_j/q_j\le 3\cdot2^D/L_*\) of them, so the union has relative length at most \(3/L_*\le\eta\). Every point outside this union was retained, so the uncovered mass is less than \(\delta X_j^{1/3}\). In particular for any heaviness threshold \(h>0\) and lost fraction \(\alpha>0\), take \(\delta=\alpha h\); on all nonexceptional \(h\)-heavy shells at least fraction \(1-\alpha\) of the shell's points lie in the union. For light shells the unconditional error asserted is **absolute on the normalized scale**, not relative to their possibly vanishing mass. On each long window one may use the empty cover on exceptional shells; the uncovered averaged normalized mass is then at most \(\delta+3\epsilon\), or at most \((2L/\beta)(\delta+3\epsilon)\) of the window's normalized mass. All parameters are chosen before the window; which cells are covered may vary by shell. Neither large energy alone nor a limit over resolutions is used to infer the almost-full-mass conclusion.

## 5. Exact uniqueness of consecutive gap sums: a quantitative constraint

All sums of nonempty consecutive gap blocks in the increasing enumeration of \(A\) are distinct: each is a positive endpoint difference, and equality of two differences gives a two-sum collision, hence identical oriented endpoints (pad the two sums by one fixed point to use \(B_3\)). In fact for each integer \(H\ge N_0\), the entire collection of future ordered pairs \(H<y<x\) in \(A\) with \(x-y\le H\) satisfies

\[
 \#\{(y,x): H<y<x,\ x-y\le H\}\, A(H)\le2H-1. \tag{3}
\]

For any finite such family, use all \(s\in A\cap[1,H]\) and the reduced outputs \(s+x-y\in[2,2H]\); the injectivity from §1 applies with \(x\) as the second positive entry. Supremizing over finite families proves (3). In particular on a late shell the normalized number of next gaps \(\le G\) is at most \((2/c)G^{2/3}/X_j^{1/3}\) when \(N_0\le G<X_j\) is an integer, even if the last gap crosses the boundary. With \(G=\lfloor u X_j^{1/2}\rfloor\), this is at most \((2/c)u^{2/3}\) when the size conditions hold. Thus condensation at the \(X_j^{2/3}\) scale does not allow typical gaps arbitrarily below \(X_j^{1/2}\) on heavy shells.

A block-length refinement: on a shell with \(m=m_j\ge1\), let \(b_*\) count **interior** gaps greater than the integer \(G\ge N_0\). Split the \(m\) points into \(B=b_*+1\) runs at these gaps. For each endpoint rank separation \(1\le k\le K\), at least \(m-kB\) pairs stay inside runs, since a run of \(r\) points contributes \((r-k)_+\ge r-k\). These pairs have difference at most \(KG\), and all the pairs from the different \(k\)'s are distinct. If \(K=\lfloor m/(2B)\rfloor\ge1\) and \(KG<X_j\), apply (3) at \(H=KG\) to get

\[
 Km/2\le(2/c)(KG)^{2/3},\qquad
 K\le (4/c)^3 G^2/m^3,\qquad B\ge c^3 m^4/(256G^2). \tag{4}
\]

The last step uses \(K\ge m/(4B)\) when \(m/(2B)\ge1\). If \(K=0\), simply \(B>m/2\). For \(G=\lfloor tX_j^{2/3}\rfloor\), \(0<t\le1/3\), the condition \(KG<X_j\) follows from \(K\le m/2\le(3/2)X_j^{1/3}\), and \(G\ge N_0\) holds for large \(j\). On \(h\)-heavy shells this gives \(B\ge \min(m/2,c^3 h^4/(256 t^2))\). Thus for fixed small \(t\) there must eventually be at least a constant of order \(t^{-2}\) many runs on every heavy shell (with the displayed coefficient; it can be less than 1). This lower bound and the window upper bound \(b_*=o(X_j^{1/3})\) at fixed \(t\), in the precise density sense of §2, are compatible. Also, for any *fixed* rank separation \(k\), interior block sums above \(tX_j^{2/3}\) number at most \(k|U_j(t/k)|\), by the union bound over their gaps, so they condense in the same finite-window sense. The bound does not extend uniformly to rank separations growing at the speed needed to exhaust (3); there is no quantitative diagonal rate in §2 that closes that loss. No zero-liminf or counterexample claim is made.

## Verification scope and integration

Run `python3 verify_gap_condensation.py` (zero arguments, standard library only); the exact finite checks are independent of the template module. Kernel-audit `gap_condensation.lean` with the fully qualified `GapCondensation` theorem names. These checks cover finite ingredients, not every step of the written argument, and are not a certificate for the open conjecture. The shared `verify_certificate.py` was not changed by this branch: integration can import `verify_gap_condensation` and call `verify_gap_condensation.verify()` (raising on failure), or run the zero-argument module as a checked subprocess; retain the consolidated **PARTIAL** label.
