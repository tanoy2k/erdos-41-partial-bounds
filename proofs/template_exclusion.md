# Discrete template exclusion for Erdős #41 — PARTIAL

Let \(A\subset\mathbb Z_{>0}\) be a \(B_3\) set: equal sums of three elements imply equality of the multisets, with repetitions allowed. Write \(A(N)=\#(A\cap[1,N])\), and assume
\[
 A(N)\ge cN^{1/3}\qquad(N\ge N_0,\ N\in\mathbb N),\quad c>0.
\tag{1}
\]
A positive liminf in `formal-conjecture.lean` gives (1) for any smaller positive \(c\); deleting zero has no effect on that liminf. We exclude certain template covers under (1), not all possible sets \(A\). Unlike the rank-law and stationary arguments, the proof works directly with integer triples and finite sliding windows. No affine lower bound on local increments is assumed.

## 1. Full finite-window bound

For \(X=2^j\), \(j\ge0\), put \(S_j=A\cap[X,2X)\), \(m_j=|S_j|\). At each integer depth \(0\le k\le j\), the cells are the \(2^k\) consecutive half-open intervals of length \(X2^{-k}\) partitioning the shell. If \(m_j>0\), define
\[
 E_j(k)=2^k\sum_C(n_C/m_j)^2,\quad n_C=|S_j\cap C|.
\]
For \(\delta>0\) call \(j\) *heavy* if \(m_j\ge\delta 2^{j/3}\). Fix \(\epsilon>0\) and \(T\ge1\). Choose an integer \(M\ge1\) with \((17/16)^M>T\), and put
\[
 K=\frac{32}{\epsilon c\delta^2},\qquad d_0=0,\qquad
 d_{i+1}=d_i+\lceil K2^{d_i/3}\rceil\ (0\le i<M),\qquad D=d_M.
\tag{2}
\]
Take an integer \(J\) with
\[
 J\ge D+3,\qquad 2^{J-D-3}\ge N_0,\qquad \delta2^{J/3}\ge4\,2^D.
\tag{3}
\]
Then for every block \([a,a+N)\) of integers with \(a\ge J, N\ge1\),
\[
 \#\{j\in[a,a+N): j\text{ heavy},\ E_j(D)\le T\}\le\epsilon(N+D-1).
\tag{4}
\]
For \(T<1\) and any allowed depth, the set counted is empty. For fixed \(T\), (4) gives upper Banach density at most \(\epsilon\) for the indicated bad-energy event at the chosen resolution; allowing starts before \(J\) costs at most \(J\) indices. Using \(\epsilon/2\) in (2) bounds the frequency by \(\epsilon\) in every such block of length \(N\ge\max(1,D-1)\).

**Nested energy and endpoints.** Rescale by \(v\mapsto (v-X)/X\). Let \(f_k\) on each cell of \([0,1)\) equal its fraction of shell mass divided by the cell length; extend by zero to \(\mathbb R\). It has integral 1, and \(\|f_k\|_2^2=E_j(k)\). For \(k\ge d\), the average on each coarse cell is \(f_d\); hence \(\langle f_d,f_k-f_d\rangle=0\), so \(\|f_k-f_d\|_2^2=E_j(k)-E_j(d)\). In particular energies are nondecreasing and \(E_j(0)=1\). If \(E_j(D)\le T\), consecutive endpoints of at least one band \([d,e]=[d_i,d_{i+1}]\) satisfy \(E_j(e)\le(17/16)E_j(d)\): otherwise multiplying the strict growth inequalities gives \(E_j(D)>(17/16)^M>T\). Use all integer depths \(d\le k<e\), a nonempty band with exactly \(e-d\) depths, including its left but not right endpoint.

**Correlation at each such depth.** For every \(s\in A\cap[1,2^{j-d-3}]\), set \(u=s/X\) and \(\tau_u f(t)=f(t+u)\). The within-cell overlap yields
\(\langle f_d,\tau_u f_d\rangle\ge(1-2^du)E_j(d)\ge(7/8)E_j(d)\); other cell contributions are nonnegative, including at the boundary with zero extension. Translation preserves the norm, so \(\|f_d-\tau_u f_d\|_2^2\le E_j(d)/4\). The squared triangle inequality applied first to the coarse difference plus the translated error, then to the error difference, gives
\[
 \|f_k-\tau_u f_k\|_2^2
 \le2\|f_d-\tau_u f_d\|_2^2+8\|f_k-f_d\|_2^2\le E_j(d).
\]
Thus \(\langle f_k,\tau_u f_k\rangle\ge E_j(k)-E_j(d)/2\ge1/2\).

**Exact lattice bridge and cancellation subtraction.** Put \(H=2^{j-k+1}\) and \(\ell=2^{-k}=H/(2X)\). Multiply the correlation by \(m_j^2\ell\): the result is \(\sum_{C,C'}n_C n_{C'}|C\cap(C'-u)|/\ell\), now in normalized coordinates. Every weight is in \([0,1]\). If it is positive, choose an overlap witness \(t\in C\), \(t+u\in C'\). Every original lattice pair \((y,x)\) in these cells obeys \(|s+y-x|<2\ell X=H\), since each coordinate differs from its witness by strictly less than one cell length. (If using integer witnesses, the unscaled half-open intervals have integer endpoints, so a positive overlap contains an integer.) The pair count is at least \(Hm_j^2/(4X)\). Here \(s<X\le x,y\), hence \(x=s\) is impossible and \(s<y\). Remove at most \(m_j\) pairs with \(x=y\); by (3), \(k\le D-1\) gives \(Hm_j/X=2^{1-k}m_j\ge8\). The remaining pair count is at least \(Hm_j^2/(8X)\). This argument counts even small \(s\le H\), but never counts their cancelled triples towards the budget.

The prefix endpoint \(2^{j-d-3}\) is an integer at least \(N_0\) by (3), and (1) supplies at least \(c2^{(j-d-3)/3}\) choices of \(s\). Multiplying the last pair bound and using heaviness, the number of reduced triples for this shell and depth, divided by \(H\), is at least
\[
 w_d:=\frac{c\delta^2}{16}2^{-d/3}.
\tag{5}
\]

**Diagonal pooling.** On reduced triples \(s<y,\ x\notin\{s,y\}\), the output \(z=s+y-x\) is injective: equality with \(s'+y'-x'\) gives \(\{s,y,x'\}=\{s',y',x\}\). If \(x\ne x'\), the right-hand multiset contains \(x\) but the left does not. Cancel \(x=x'\), then use order to recover both positive entries. Assign each counted shell one successful band, and send depth \(k\) of this band to row \(r=j-k\). In a fixed row the width \(H=2^{r+1}\) is common. Different participating shells in a row use disjoint triples since their \(y\)'s lie in disjoint shells; a shell appears at most once per row. The strict window contains exactly \(2H-1\) integers, so the sum of the charges \(w_d\) in a row is at most \((2H-1)/H<2\) if nonempty. Each shell sends at least \((e-d)w_d\ge 2/\epsilon\) total charge by (2). All rows lie from \(a-D+1\) through \(a+N-1\), inclusive, exactly \(N+D-1\) possible rows. Summing gives (4). Overlaps between different output windows in different rows do not matter: each row is bounded separately.

## 2. Heavy shells have a positive lower frequency

The \(\binom{m+2}{3}\) unordered triple sums from \(m\) elements of an interval of length \(L'\) are distinct integers in an interval of length \(3L'\). Thus \(m^3\le18L'+6\) and in particular \(A(X-1)\le 3X^{1/3}\) for integer \(X\ge1\). Fix any integer \(L\ge1\) such that \(c2^{(L-1)/3}\ge6\), and set
\[
 \delta=\frac c2\,2^{-1/3}(2^{1/3}-1).
\tag{6}
\]
For any start \(a\ge0\) with \(2^{a+L-1}\ge N_0\), let \(X=2^a\), \(Y=2^{a+L}\). The combined count in \([X,Y)\) is at least \(A(Y/2)-A(X-1)\ge(c/2)(Y/2)^{1/3}\) by choice of \(L\). If all \(L\) shells were light, their combined count would be strictly less than
\[
 \sum_{j=a}^{a+L-1}\delta2^{j/3}
 =\delta\frac{Y^{1/3}-X^{1/3}}{2^{1/3}-1}
 <(c/2)(Y/2)^{1/3}.
\]
So there is a heavy shell in each such block of length \(L\). Disjoint complete blocks give at least \(\lfloor N/L\rfloor\) heavy shells in every sufficiently late window of length \(N\). This does not assert a dyadic increment bound on every shell.

## 3. Arbitrary subsets of upper-majorant covers

On shell \([X,2X)\), suppose finitely many template pieces \(T_{j,i}\) in actual integer coordinates have selected subsets whose union contains all of \(S_j\). They may overlap, and the selected subsets need not be uniform. Suppose \(b_{j,i},e_{j,i}\ge0\) and for every half-open subinterval \(I\subseteq[X,2X)\), including the full shell,
\[
 \#(T_{j,i}\cap I)\le b_{j,i}|I|/X+e_{j,i},\qquad
 B_j=\sum_i b_{j,i}/X^{1/3},\quad R_j=\sum_i e_{j,i}/X^{1/3}.
\tag{7}
\]
For any \(0\le D\le j\), every cell satisfies \(n_C\le X^{1/3}(2^{-D}B_j+R_j)\) by the union bound. Since \(\sum_C n_C=m_j\), on heavy shells
\[
 E_j(D)\le\frac{2^D\max_C n_C}{m_j}\le\frac{B_j+2^D R_j}{\delta}.
\tag{8}
\]
This is a one-sided domination statement, with no equidistribution assertion about the selected points.

Use (6), \(\epsilon=1/(8L)\), and (2)–(3). In every block starting at \(a\ge J\) with \(N\ge\max(4L,D-1)\), at least \(N/(2L)\) indices are heavy and have \(E_j(D)>T\): subtract (4) from \(\lfloor N/L\rfloor\), using \(\epsilon(N+D-1)\le N/(4L)\) and \(1\le N/(4L)\). At each of those indices either there is no proposed cover or *every* cover satisfying (7) must obey
\[
 B_j+2^D R_j>\delta T.
\tag{9}
\]
In particular, for any bound \(B\ge0\), choose \(T=\max(1,(B+1)/\delta)\). On at least this proportion of **all** dyadic shells in each permitted window, a cover with \(B_j\le B\) requires \(R_j>2^{-D}\). This forbids covering every sufficiently late shell (even every sufficiently late heavy shell) by such covers with \(\sup B_j<\infty\) and \(R_j\to0\). More generally (4) controls the finite-window frequency of all heavy indices with \(B_j+2^D R_j\le \delta T\).

**An explicit slow rate.** Keep \(c,N_0,\delta,L,\epsilon\) fixed as above and run (2) indefinitely. Take a nonnegative integer \(C\) satisfying \(C\ge3+\lceil\log_2 N_0\rceil\) and \(\delta2^{C/3}\ge4\) (increase \(N_0\) to 1 if needed). Then \(J=3D+C\) suffices. In each log-index block \([n,2n)\) with \(n\ge4L\) and \(n\ge3d_1+C\), take \(M(n)=\max\{i\ge1:3d_i+C\le n\}\), \(D(n)=d_{M(n)}\), and \(T(n)=(17/16)^{M(n)-1}\). The hypotheses hold, and (9) with these parameters holds (or there is no cover) on at least \(n/(2L)\) indices in the block. This is a staircase rate on a fixed positive proportion of each multiplicative window in the log index: \(T(n)\to\infty\) with the explicit, very slow recursive schedule given above. For example, on those covered indices, if \(R_j\le2^{-\gamma j}\) eventually for some \(\gamma>0\), one can additionally restrict the definition of \(M(n)\) to \(d_i\le\gamma n/2\) (still \(M(n)\to\infty\)); then \(B_j>\delta T(n)-2^{-\gamma n/2}\). No polynomial growth or pointwise deterioration without a frequency qualification is claimed.

## 4. Self-contained application to spatially uniform finite \(B_3\) templates

Here is one explicit family at the cubic scale, not relying on a finite-field character-sum estimate. For a prime \(p>3\), a dyadic \(X\ge9p^3\), and \(h=\lfloor X/p\rfloor\), set
\[
 T_{X,p}=\{X+t h+3p\,[t^2]_p+[t^3]_p:0\le t<p\},
\tag{10}
\]
where \([\cdot]_p\) denotes the least nonnegative remainder. It lies in \([X,2X)\): the low part is in \([0,(3p+1)(p-1)]\subset[0,h)\), so every point occupies its own slot \([X+th,X+(t+1)h)\). When \(9p^3\le X<18p^3\), its size is comparable to \(X^{1/3}\). Such dyadic \(X\) exists for each prime, but neither availability at every shell nor a prime gap estimate is needed for the exclusion theorem.

It is \(B_3\): subtract \(3X\) from a triple sum. Three low parts total at most \(3(3p+1)(p-1)<9p^2\le h\), hence division by \(h\) recovers the sum of the \(t\)'s and the sum of the low parts. The sum of the three cube residues is \(<3p\); dividing the low sum by \(3p\) then recovers the two separate residue sums. Over \(\mathbb F_p\), equality now holds for the first three power sums \(P_1,P_2,P_3\). The elementary symmetric coefficients are determined by \(e_1=P_1,\ 2e_2=e_1P_1-P_2,\ 3e_3=P_3-e_1P_2+e_2P_1\), identities obtained by expansion. Since 2 and 3 are invertible, the monic cubic whose roots are the three \(t\)'s agrees, including multiplicity (evaluate at one root, cancel its linear factor and repeat). The representatives \(0\le t<p\) give equality of the original multisets.

For every interval of length \(v\), the number of its template points is at most \(pv/X+3\). Indeed let \(q=X/p\). Relative to the ideal grid point \(X+tq\) the displacement is the low part minus \(t(q-h)\); it is in \((-q,q)\) since the low part is \(<h\le q\) and \(t(q-h)<p\le q\). An interval of length \(v\) enlarged by \(q\) at each end contains at most \((v+2q)/q+1\) points of a grid of spacing \(q\). This argument also allows integer translates and clipping to the shell, with the same upper bound in the actual coordinates. Thus for at most a fixed \(r\) such templates per shell, \(B_j=\sum p/X^{1/3}\le r/9^{1/3}\) and \(R_j\le3r/X^{1/3}\). Arbitrarily selected subsets cannot form eventual covers under (1). The same test applies to other families, including Bose–Chowla-type templates, **if** an appropriate uniform upper discrepancy estimate in their actual integer representatives is supplied. Being \(B_3\) alone does not imply (7) with small discrepancy, and we invoke or verify no external finite-field estimate for Bose–Chowla representatives here.

## 5. Verification scope

`python3 verify_template_exclusion.py` runs deterministic exact finite arithmetic and combinatorial checks. `python3 verify_certificate.py` is the **PARTIAL** entry point and retains the pre-existing continuum finite checks. Independently audit `template_exclusion.lean` with qualified `TemplateExclusion` names and `discrete_energy_plateau.lean` with qualified `DiscreteEnergyPlateau` names (see the entry point's scope message and audit record). Lean certifies the stated finite lemmas, not all analytic/combinatorial steps in this note or the open conjecture. Finite tests do not prove the infinite theorem; §§1–4 are the mathematical proof. No integer counterexample is constructed.
