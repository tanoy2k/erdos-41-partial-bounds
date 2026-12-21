# Deterministic affine-shell scarcity for Erdős #41

Let A be a B₃ set of positive integers, and write A(t)=#(A∩[1,t]) for real t≥0. The hypothesis in `formal-conjecture.lean` is multiset uniqueness of triple sums, with repetitions allowed. Removing 0, if present, preserves the condition and the counting function. Assume A(t)≥c t^(1/3) for t≥T, with c>0 and T≥1. If the eventual envelope is only stated at integers, decreasing c strictly and enlarging T gives the real version by flooring.

For X>0 and λ>0, set

    Eλ(X) = X^(-1/3) inf_{a∈ℝ, b≥λ X^(-2/3)} sup_{X≤t≤2X} |A(t)−a−bt|.

On I_X=[17X/16,31X/16] also define the normalized lower-density defect

    Dλ(X) = X^(-1/3) sup_{u≤v in I_X} [λ X^(-2/3)(v−u)−(A(v)−A(u))].

This is nonnegative and Dλ≤2Eλ by subtracting the two affine approximation inequalities and taking the infimum. There is no need to assume an attained best fit.

## Finite packing theorem

For a common integer H≥1, let X run through any family whose intervals (X,2X] are pairwise disjoint and which satisfies X/4≥T, H/X≤min(1/16,c³/768). Then

    #{X : Dλ(X) ≤ (λ/4) H/X} ≤ 8/(c λ²).

In particular this holds for the subfamily Eλ(X)≤(λ/8)H/X. The estimate is for finite subfamilies first, then all subfamilies by taking suprema of finite counts.

For any interval of length L containing m elements, there are m(m+1)(m+2)/6 distinct integer triple sums in an interval of length 3L. Thus m³≤18L+6; in particular A(H)^3≤18H+6≤24H for H≥1. Since 24H≤c³X/32, at least (c/2)(X/4)^(1/3)≥(5c/16)X^(1/3) choices of s lie in (H,X/4]. The last estimate uses (5/8)³≤1/4.

Take y in A∩(17X/16,13X/8]. Its count, by the defect bound, is at least λ X^(1/3)(9/16−H/(4X))≥(35/64)λ X^(1/3). For every such (s,y) take x in A∩(y+s−H,y+s+H]. Both endpoints lie in I_X: the left endpoint is >y since s>H, and the right endpoint is ≤(13/8+1/4+1/16)X=31X/16. Its count is at least (7/4)λ H X^(-2/3), again by the defect bound. All counts are exact differences A(v)−A(u) even for noninteger endpoints. In particular the last count, when very small on the right, still forces at least one integer point; there is no extra rounding loss. These choices obey s<y<x, with x,y∈(X,2X]. Their product count is at least (1225/4096)c λ²H≥c λ²H/4.

The output z=s+y−x is an integer in [−H,H), a set of exactly 2H outputs. Equality of two outputs yields the multiset equality {s,y,x′}={s′,y′,x}. If x≠x′ the right contains x but the left does not. Cancel x=x′ and use s<y and s′<y′ to identify the two positive entries in order. A triple cannot occur in two shells because its y belongs to only one of the disjoint intervals. Pooling gives the claimed bound.

Thus with j₀ any integer ≥4 with 2^j₀≥768/c³, every integer H≥1 with 2^j₀H≥4T satisfies

    ∑_{j≥j₀} 1{Eλ(2^j H)≤(λ/8)2^(−j)} ≤ 8/(c λ²).

In particular there is no upper cut-off in j nor any requirement that λ H X^(−2/3) be large. The count theorem itself allows arbitrary real starting scales X.

## Double-counting sliding windows

Use B=floor(8/(c λ²)), q=λ/16 and the same j₀. The case B=0 is allowed. Fix any phase 1≤R<2 and put X_k=R2^k. Choose an integer K≥max(0,j₀) so that 2^K≥4T and

    (λ/8) 2^((K+1)/3) ≤ 2^K.                                      (1)

Such K exists and (1) remains valid for k≥K, since the ratio of the left side to the right decreases geometrically. The same K works for every R. Let F_k denote either Eλ(X_k) or Dλ(X_k)/2, with the same choice throughout. Put

    ℓ_k = #{j≥j₀ : F_k ≤ q 2^(−j)}.

For the claims about **untruncated** depth below we use F_k=Eλ(X_k). On a shell with a jump in (X_k,2X_k], comparison of the value at the jump and the left limit of A shows Eλ(X_k)≥1/(2X_k^(1/3)). On a shell with no such jump, A is constant on the closed shell and Eλ(X_k)≥λ/2 by comparing its endpoints. Hence if Eλ(X_k)≤q 2^(−j) for j≥j₀, then 2^j≤(λ/8)X_k^(1/3)≤2^k by (1). In particular ℓ_k is finite and all contributing j satisfy j≤k.

For either choice of F_k, first count the contributing j with j≤k. Pair (k,j) with row i=k−j≥0 and use H_i=floor(R2^i). Since R2^i≥1, R2^i/2≤H_i≤R2^i, so

    2^(−j−1) ≤ H_i/X_k ≤ 2^(−j).

The floor inequality follows by writing n=floor(R2^i)≥1 and R2^i<n+1≤2n. In each row, the shells have disjoint (X_k,2X_k], satisfy the size hypotheses, and Dλ(X_k)≤2q 2^(−j)≤(λ/4)H_i/X_k. Thus each row contains at most B pairs. No stationarity is used.

For a block k=m,...,m+N−1 with m≥K, and an integer L≥1 with m≥j₀+L−1, the first min(ℓ_k,L) pairs for each column are all counted (allow ℓ_k=∞ for Dλ/2). Their rows lie in [m−j₀−L+1,m+N−1−j₀], a set of N+L−1 integers. Therefore

    ∑ min(ℓ_k,L) ≤ B(N+L−1).                                     (2)

For Eλ the extra condition m≥j₀+L−1 is unnecessary: all pairs counted in (2) already have nonnegative rows. The set of columns with F_k≤q2^(−(j₀+L−1)) is exactly the set with ℓ_k≥L. Its cardinality is at most B(N+L−1)/L. Thus for Eλ the upper frequency (limsup as N→∞, uniformly over all starts m≥K and all phases R) is at most B/L. For Dλ/2 the same holds among starts at least max(K,j₀+L−1); allowing any m≥K adds at most j₀+L−1 earlier indices, which does not change the limiting frequency. For ε≤q2^(−j₀), use L=1+floor(log₂(q/ε))−j₀ to obtain upper frequency O(1/log(1/ε)) for fixed c,λ. Also, if L≥B+1 there cannot be B+1 successive columns with ℓ_k≥L: their first B+1 rows have a common row. This works for Eλ from K onward and for Dλ/2 if the first column has k≥max(K,j₀+B). The identical proof uses only those B+1 rows even if L is much larger.

For Eλ, the full set of rows for a column with ℓ_k>0 is the integer interval [k−j₀−ℓ_k+1,k−j₀]. In a block beginning at m, discard the columns whose row intervals reach below m−j₀. There are at most B such columns, since all include the row m−j₀−1 (if that row is negative, there are none). The retained columns have ∑ℓ_k≤BN, by counting only the N rows [m−j₀,m+N−1−j₀]. Without discarding, ∑ℓ_k≤B(m+N−j₀) by counting from row 0. These are, respectively, a uniform trimmed mean bound in arbitrary sliding windows, and an untrimmed bound in prefixes or windows with m=O(N).

Precisely, let log₂⁺(w)=max(0,log₂ w), d_k=log₂⁺(1/Eλ(X_k)) and a=max(0,j₀−log₂ q). The definition of depth gives d_k≤a+ℓ_k, including at thresholds. Thus the retained sum is at most (a+B)N, and the untrimmed block mean is at most a+B(1+(m−j₀)/N). Uniformly on every block, ∑min(d_k,a+L)≤aN+B(N+L−1). These statements do not give an untrimmed bound independent of the start for arbitrarily short sliding windows. Abstract row packing alone cannot do so: ℓ_k=floor(k/4) on k=2^n and zero otherwise gives disjoint row intervals for all sufficiently large n, but arbitrarily large mean depth on windows of length floor(sqrt(k)) ending at those k. This is only a limitation of the row argument, not a B₃ example.

## Stronger physical oscillation bound, without stationary tangents

Let λ=c/6, B=floor(288/c³), choose j₀ minimal as above, and define

    ε₀ = (c/96) 2^(−j₀−B),  G(X)=∫₁² |(Xt)^(-1/3) A(Xt)−X^(-1/3) A(X)|² dt/t.

For all sufficiently large X, **some** shell in X,2X,...,2^B X has G≥ε₀³/64. Indeed apply the bounded-run statement to Dλ/2 with L=B+1 and k≥max(K,j₀+B), representing X=R2^k uniquely with 1≤R<2. Then on some shell Dλ/2>ε₀. Write b=X^(-1/3)A(X) on that shell. The interval bound gives b≤3 for X≥1, and the envelope gives b≥c. The derivative of bt^(1/3) on [1,2] is between b/6 and b/3, hence between λ and 1. Therefore if |X^(-1/3)A(Xt)−bt^(1/3)|≤ε₀ throughout [17/16,31/16], the normalized deficit Dλ would be at most 2ε₀, a contradiction. At some point t₀ in that interior interval the difference is either >ε₀ or <−ε₀. Since A is nondecreasing and the reference increases at speed at most 1, the difference remains >ε₀/2 on [t₀,t₀+ε₀/2] in the first case, or <−ε₀/2 on [t₀−ε₀/2,t₀] in the second. These intervals are contained in [1,2] since c≤3 and ε₀/2≤1/16. After multiplying the difference by t^(-1/3) its absolute value is at least ε₀/4 there, and dt/t≥dt/2. This proves G≥ε₀³/64.

All these G are measurable: the counting functions are Borel and the integral defining G is over a compact interval. For every sufficiently late block of logarithmic length (B+1) log 2, integrate the pointwise assertion over the initial phase interval of length log 2. This gives an integral lower bound (log 2) ε₀³/64 for the entire block. Partition longer windows into complete blocks and a remainder with nonnegative integrand. The contribution of any piece before the fixed starting threshold can be discarded at loss at most a fixed length. In particular

    liminf_{S→∞} inf_{U≥0} (1/S) ∫_U^(U+S) G(e^u) du  ≥  Δ(c) := ε₀³/[64(B+1)].

For integers, the same estimate holds at the origin for the harmonic mean (log N)^(-1)∑_{n≤N}G(n)/n. In fact for X∈[n,n+1) one has A(X)=A(n), |A(tX)−A(tn)|≤2 for 1≤t≤2, and the mean-value theorem plus the interval bound gives a uniform O(n^(-1/3)) bound for the change in the normalized counts. The normalized counts are uniformly bounded, so |G(X)−G(n)|=O(n^(-1/3)). Using 0≤1/n−∫_n^(n+1) dt/t≤1/n² gives a total O(1) error before division by log N.

The older bound in `stationary_oscillation.md` for this same physical statistic was δ(c)=2^(−22)(c2^(−(m+2))/24)^5, m=1+ceil(55296/c³). Here log₂(1/Δ(c))=864/c³+O(log(1/c)) as c↓0, versus log₂(1/δ(c))=276480/c³+O(log(1/c)); the coefficient ratio is 320. Indeed B=288/c³+O(1), and j₀=O(log(1/c)); more explicitly 768/c³>16 for c≤3, so 2^(−j₀)>c³/1536. This compares lower bounds on oscillation, not upper bounds on the liminf in #41.

## Variable lower profiles

No global envelope is needed for the following version. For each shell, let ρ_X be a nonnegative integrable function on [17/16,31/16], and e_X≥0, with

    (A(v)−A(u))/X^(1/3) ≥ ∫_(u/X)^(v/X) ρ_X(t) dt − e_X   (u≤v in I_X).

Use any common integer H≥1 and disjoint shells with H/X≤1/16. Let P_X be the positive part of ∫_(17/16)^(13/8) ρ_X−e_X, and for s∈A∩(H,X/4] let Q_X(s) be the infimum, over real y∈[17X/16,13X/8], of the positive part of ∫_((y+s−H)/X)^((y+s+H)/X) ρ_X−e_X. The exact same half-open choices give the profile inequality

    ∑_X X^(2/3) P_X ∑_{s∈A∩(H,X/4]} Q_X(s) ≤ 2H.

Each y count is at least X^(1/3)P_X and each x count is at least X^(1/3)Q_X(s); if either vanishes the corresponding lower bound is just zero. In particular local slopes λ_X>0 and defects D_{λ_X}(X)≤(λ_X/4)H/X imply

    ∑_X [(A(X/4)−A(H))/X^(1/3)] λ_X² ≤ 512/245,

using the same y and x constants 35/64 and 7/4. This retains the exact prefix mass and permits a different lower-density profile on every shell. The hypothesis is an interval increment bound, not just a bound on cumulative counts. A positive cumulative liminf ensures enough small summands, but does not ensure that accurately affine shells or shells with suitably small lower-density defect occur often. The results do not exclude any remaining sufficiently small positive liminf and do not settle Erdős #41.
