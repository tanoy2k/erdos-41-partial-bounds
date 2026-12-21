# An exact pooled reverse-rank bound for infinite B₃ sets

This is a quantitative partial result on Erdős #41, not a proof of its zero-liminf conjecture. Let \(A(N)=|A\cap[1,N]|\), and take the multiset B₃ condition from `formal-conjecture.lean`. We prove a strict upper bound below \(22955201/20000000=1.14776005\) for \(\liminf_{N\to\infty}A(N)/N^{1/3}\). This document proves the analytic reduction; `pooled_reverse_verify.py` checks its finite rational inequalities using the integer rows in `pooled_reverse_witness.json`.

## 1. Harmonic rescaling at the rank ceiling

Delete 0 if present (it is not counted and deletion preserves B₃), and write the remaining infinite set as \(a_1<a_2<\cdots\); put \(a_0=0\) only for evaluating floors, not as an allowed summand. Suppose \(L=\liminf A(N)/N^{1/3}>c>0\). Put \(C=c^{-3}\). At \(N=a_j\) the count is \(j\), so for some \(J_0\) we have \(a_j\le C j^3\) for all \(j\ge J_0\). In particular there is a finite \(K\) with \(a_j\le K j^3\) for every \(j\ge1\).

Use the positive weights \(1/j\), normalized by \(H_M=\sum_{j=1}^{M}1/j\), and denote their mean by \(\mathbb E_M\). Choose one sequence \(M\to\infty\) along which \(\mathbb E_M[a_j/(Cj^3)]\to q\in[0,1]\). Such a sequence exists by boundedness; finitely many earlier ranks have weight tending to zero. For every fixed \(\lambda>0\), on that same sequence,

\[
\mathbb E_M\frac{a_{\lfloor\lambda j\rfloor}}{Cj^3}\longrightarrow \lambda^3q. \tag{1}
\]

Indeed put \(f(x)=a_{\lfloor\lambda x\rfloor}\). It is nondecreasing and \(O_\lambda(x^3)\) for \(x\ge1\). On \([j,j+1]\), comparing \(f(x)x^{-4}\) to \(f(j)j^{-4}\) costs at most \((f(j+1)-f(j))j^{-4}+f(j)(j^{-4}-(j+1)^{-4})\) in absolute integral error. The first term is summable by summation by parts (the boundary term is \(O_\lambda(M^{-1})\) and the differences of weights are \(O(j^{-5})\)); the second is \(O_\lambda(j^{-2})\). In the comparison integral over \([1,M+1]\), substitute \(y=\lambda x\); the result is \(\lambda^3\int_\lambda^{\lambda(M+1)}a_{\lfloor y\rfloor}y^{-4}\,dy\). Replacing the endpoints by \(1,M+1\) costs \(O_\lambda(1)\), since the integrand is \(O(1/y)\) at infinity and the lower endpoints are fixed and positive. Compare again at \(\lambda=1\), then divide by \(CH_M\). This proves (1) for each fixed ratio with no further subsequence and no pointwise regular variation. Below, write \(d=1-q\).

## 2. One packing budget; the ordinary lower bound

For \(1\le i\le j\), \(k\ge1\), \(k\ne i,j\), the map

\[
(i,j,k)\mapsto s=a_i+a_j-a_k
\]

is injective. Equality with \(s'=a_{i'}+a_{j'}-a_{k'}\) gives multiset equality \(\{a_i,a_j,a_{k'}\}=\{a_{i'},a_{j'},a_k\}\). If \(k\ne k'\), the left cannot contain \(a_k\) but the right does. After cancelling the common entry the ordered positive pairs coincide. Repetitions within a positive pair would be allowed by this argument; the two cancellations with the negative index are excluded.

Use \(i=\lfloor tj\rfloor\), \(k=\lfloor uj\rfloor\) on the disjoint domains

\[
O=(0,1)^2,\qquad R=\{0<t<1<u,\ u^3<1+t^3\}.
\]

On each domain define \(w_j(t,u)=Cj^3/s\) if the indices are valid as above and \(s>0\), and zero otherwise (in particular at \(s=0\)). Set \(W_M=\mathbb E_M w_j\). For each \(j\), one floor cell has area \(j^{-2}\); intersecting it with the domains only shrinks it. There is no reuse: ordinary contributing indices have \(k<j\) and reverse contributing indices have \(k>j\) (the floor strip \(k=j\) in the reverse region is invalid). For \(j\le M\), positive \(s\) are integers at most \(2a_M\); different contributing triples give different \(s\). Thus

\[
\int_{O\cup R} W_M\le \frac{C}{H_M}\sum_{s=1}^{2a_M}\frac1s\le 3C+o(1), \tag{2}
\]

using \(a_M=O(M^3)\) and \(H_M=\log M+O(1)\). No extra multiplicity or budget factor is used when pooling regions.

For fixed \((t,u)\in O\) off the measure-zero diagonal, all large \(j\) have valid ranks (in particular both floors eventually positive and distinct) and \(s>0\) since \(k<j\). Write \(D=1+t^3-u^3>0\) and \(X_j=s/(Cj^3)\), with the expression extended using \(a_0\) where necessary. Equation (1) gives \(\mathbb E_M X_j\to qD\); the same limit holds when omitting any fixed finite set of ranks. With \(J\) large enough, weighted Cauchy–Schwarz gives

\[
W_M(t,u)\ge\frac{(\mathbb E_M\mathbf1_{j\ge J})^2}{\mathbb E_M(\mathbf1_{j\ge J}X_j)}\quad(M\ge J).
\]

The numerator tends to 1. Fatou for the nonnegative \(W_M\) and (2) exclude \(q=0\), since in that case the lower limit is infinite almost everywhere in \(O\). With \(q>0\), Fatou gives \(\liminf_M\int_O W_M\ge B_* /(1-d)\), where \(B_*=\int_O D^{-1}\,dt\,du\). This argument is valid for an extended integral: no dominated convergence or numerical quadrature is used at the ordinary singular corner. In particular (2) bounds that integral under our hypothesis.

## 3. A pooled reverse affine line

Each witness partitions \(t\) into the \(n\) rows with endpoints \(i/n,(i+1)/n\); on a row \([a,b]\) with length \(ell\) in u-cells, it selects the intervals \([1+k/m,1+(k+1)/m]\), \(0\le k<ell\), where the constant tangent parameter \(r\) is the listed integer divided by `scale`. Endpoints can be taken open for integration; no line of positive area is lost. Write \(T=1+t^3\), \(T_0=1+a^3\), \(U=u^3\), and \(h=1-U/T\). The checker requires the uppermost \(u\) endpoint cubed to be **strictly less** than \(T_0\) in each nonempty row, so all rectangles are inside \(R\) up to boundaries and \(h>0\). Empty rows contribute zero.

Fix \(t\) in a nonempty row. For large \(j\) both \(i=\lfloor tj\rfloor\) and \(j\) are at least \(J_0\); at any selected \(u\), \(k\ge j\) and is under the ceiling. The same deficit applies across the entire row at this \(t,j\):

\[
y_j=1-\frac{a_i+a_j}{Cj^3 T}\in[0,1],\qquad X_j=\frac{a_i+a_j-a_k}{Cj^3}\ge T(h-y_j).
\]

The ceiling is applied to the floored ranks and \(i/j\le t\), \(k/j\le u\). For a valid index triple the following elementary tangent bound holds:

\[
w_j\ge 2r-r^2X_j-\mathbf1_{y_j\ge h}\bigl(2r+r^2T(y_j-h)\bigr). \tag{3}
\]

If \(X_j>0\), then \(X_j^{-1}-(2r-r^2X_j)=(1-rX_j)^2/X_j\ge0\), and the subtracted penalty is nonnegative. If \(X_j\le0\), then \(y_j\ge h\) and \(-X_j\le T(y_j-h)\), so the right side is nonpositive. Equality \(X_j=0\) therefore never requires a reciprocal. For fixed \(t\) and large \(j\), the only invalid reverse floors on the selected intervals are \(k=j\), in a strip of \(u\)-length at most \(1/j\). On that strip one can account for omitting (3) by subtracting a constant times \(1/j\) from the **integrated** baseline: \(2r-r^2X_j\) is uniformly bounded in absolute value by the global cubic bound and the finite grid parameters, and the penalty is nonnegative. The finitely many earlier ranks for each \(t\) can be omitted before averaging, since \(w_j\ge0\) and bounded expressions from those ranks have vanishing harmonic weight.

The integrated penalty on the row for real \(z\in[0,1]\) is

\[
P_T(z)=\int_{\rm row\ u\ cells} \mathbf1_{U\ge T(1-z)}\bigl(2r+r^2(U-T(1-z))\bigr)\,du. \tag{4}
\]

At fixed \(z\), increasing \(T\) shrinks the active set and decreases the nonnegative integrand on that set. Consequently \(P_T(z)\le P_{T_0}(z)\). We find a rational cap \(M_a\ge0\) with \(P_{T_0}(z)\le M_a z\) as follows.

The integral is continuous on \([0,1]\) (the only changing indicator boundary at a fixed \(z\) is a singleton in \(u\)). The breakpoints are \(z=1-u_e^3/T_0\) for every cell endpoint \(u_e\), together with 0 and 1. Between consecutive breakpoints, either the set of active cells is fixed and the integral is affine, or the moving lower limit \(v=(T_0(1-z))^{1/3}\) is inside a single cell. Differentiation there gives a moving-boundary term \(2rT_0/(3v^2)\) plus \(T_0\int_{u\ge v}r^2\,du\) over selected cells. Both terms are nondecreasing on that interval; hence the integral is convex on each closed piece by continuity. No convexity across breakpoints is needed. At \(z=0\) and up to the smallest positive breakpoint the integral is zero (strict selection puts that breakpoint above zero; at the breakpoint itself only a singleton may contribute). At every other endpoint of positive \(z\), evaluate \(P_{T_0}(z)/z\) exactly and take the maximum together with 0. At an endpoint associated with \(U_e=u_e^3\), the active full cells form a suffix and the value is \(\int_{\rm suffix}(2r+r^2u^3-U_e r^2)\,du\). At \(z=1\) every cell contributes and \(U_e\) in that expression is replaced by 0. This is exactly the suffix computation of the checker. Convexity of \(P_{T_0}(z)-M_a z\) on each piece now proves the desired cap for every \(z\), including both endpoints.

For the harmonic average, (1) gives \(\mathbb E_M X_j\to(1-d)(T-U)\) and \(\mathbb E_M y_j\to d\) for each fixed \(t,u\); in the second formula it suffices to average only ranks at or beyond the fixed threshold for that \(t\). Apply the penalty bound to the **integral** of (3) before averaging, obtaining at most \(M_a y_j\) in total penalty, not a separate cost per reverse cell. Averaging the strip error gives \(O(H_M^{-1}\sum_{j\ge1}j^{-2})=o(1)\). The harmonic averages of the affine baseline are uniformly bounded on the finite rectangles, because \(a_j\le K j^3\), \(t,u\) are bounded, and the finitely many \(r\)'s are fixed. Dominated convergence first over \(u\) and then over \(t\) therefore evaluates the integrals of these averages. Equivalently, for each \(t\) use the resulting lower limit for the nonnegative integrated \(W_M\), then apply Fatou over \(t\). No convergence of the penalty itself or of a joint deficit law is required.

More explicitly, let the full-row \(u\) integrals of \(2r,r^2,r^2u^3\) be \(A_a,H_a,K_a\), respectively. The average of \(T\) on the row is \(\bar T=1+(a^3+a^2b+ab^2+b^3)/4\); use this exact average, not the lower endpoint used for the penalty. Thus with \(G_a=\bar T H_a-K_a\), the integrated reverse lower bound from this row is

\[
(b-a)\bigl(A_a-G_a+(G_a-M_a)d\bigr).
\]

Summed over the disjoint rows, this is a line \(\alpha+\beta d\). One may round each row's two coefficients downward separately, even when negative, since \(d\ge0\). Each witness line bounds the same quantity \(\liminf_M\int_R W_M\) from below (cells omitted by the witness contribute nonnegatively). Therefore the lines combine by **maximum**, not by sum; the zero line is also valid. Combining ordinary and reverse lower limits in (2), we obtain

\[
3C\ \ge\ \frac{B}{1-d}+\max\bigl(0,\max_w(\alpha_w+\beta_w d)\bigr),\qquad 0\le d<1, \tag{5}
\]

for any rational \(B\le B_*\) and for the rounded witness lines. In particular the case \(d=0\) is permitted, and \(d=1\) was excluded in Section 2.

## 4. Exact ordinary lower sum and global verification

The ordinary calculation reuses the incumbent's rectangle-mean method, with a different grid resolution. The cube mean on \([p/m,q/m]\) is \((p+q)(p^2+q^2)/(4m^3)\). On each ordinary rectangle Cauchy–Schwarz gives \(\int D^{-1}\ge\operatorname{area}/\operatorname{mean}(D)\) (also true if the left side is infinite). Use `n=192`, `levels=23`, \(m=n2^{\mathrm{levels}-1}\). The list of integer coordinates is 0, then \(i2^k\) for \(k=0,\ldots,21\) and \(i=n,\ldots,2n-1\), then \(m\). The \(u\) grid is its reflection. These are exact finite partitions up to null boundaries, with a geometric refinement toward \(t=0, u=1\). For rectangle side lengths \(dt/m,du/m\), and scaled cube means \(T_i/(4m^3)\), \(U_j/(4m^3)\), its contribution is bounded below by the rational \(4m\,dt\,du/(4m^3+T_i-U_j)\). The verifier sums these using downward rounding to multiples of \(10^{-14}\) in each rectangle. It also rounds the reverse row coefficients to multiples of \(10^{-14}\), using integer floor, not truncation toward zero.

The witness data have seven specifications: 40 rows, \(u\)-width \(1/144\), \(r\) denominator \(10^7\), generated originally at deficits 0.04 through 0.10 in increments of 0.01. Only the saved integers are used by the verifier; no floating-point optimization or numerical quadrature is trusted. For target \(F\), to prove (5)'s right side at least \(F\) using a line, multiply by \(1-d\), giving

\[
-\beta d^2+(\beta-\alpha+F)d+(B+\alpha-F)\ge0.
\]

The checker splits \([0,1]\) at every interior pairwise intersection of the rounded lines, including the zero line. On each of the resulting 29 closed intervals, a line maximizing at the midpoint also maximizes throughout the interval, with ties allowed at endpoints. The checker verifies the quadratic's minimum at both endpoints and at its vertex if strictly interior and convex. At \(d=1\) only the polynomial is checked, not a reciprocal. It also checks exact attainment of the rounded envelope minimum at \(d=370429214717/6652878668173\), with

\[
F=\frac{8292902330412232619964599886492838633157}{4179637395277254503205588800000000000000}.
\]

From (5), \(L>c\) implies \(3c^{-3}\ge F\); the final rational check \(Fc^3>3\) contradicts it for \(c=22955201/20000000\). In fact the same fixed \(F\) implies \(L\le (3/F)^{1/3}<c\), by applying the ceiling argument for every positive \(c'<L\).

### Reproduction

Run from the attempt directory, with no arguments:

```text
$ python3 pooled_reverse_verify.py
Ordinary B >= 173164169248797/100000000000000
Pooled (alpha, beta) >= componentwise:
  7649364972943/25000000000000 -144861331741173/50000000000000
  27996433580797/100000000000000 -232738975473771/100000000000000
  5154771658499/20000000000000 -192821703464733/100000000000000
  23722733180341/100000000000000 -20220824941503/12500000000000
  4379869531309/20000000000000 -68929119619949/50000000000000
  5111668276227/25000000000000 -120745739358477/100000000000000
  9439318645571/50000000000000 -52184255378931/50000000000000
Certified deficit intervals: 29
Envelope minimum attained at d = 370429214717/6652878668173
Certified combined coefficient F = 8292902330412232619964599886492838633157/4179637395277254503205588800000000000000
PASS: liminf < 22955201/20000000 (F*c^3 > 3)
```

Observed exit status: 0; stderr was empty. The script uses only the Python standard library and the adjacent `pooled_reverse_witness.json`. The independent 1.17 fallback, `harmonic_rank.md` and `harmonic_rank_verify.py`, was not modified.
