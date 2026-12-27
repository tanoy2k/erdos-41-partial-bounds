# AUDIT_BRIDGE — Erdős Problem #41 (`liminf < 2269/2000 = 1.1345` & `no_density_cubic`)

## Scope & Verdict Classification (`PARTIAL`)

- **Open Conjecture (`erdos_41`)**: Whether $\liminf_{N \to \infty} |A \cap [1, N]| / N^{1/3} = 0$ for every infinite $B_3$ set $A \subseteq \mathbb{N}$ remains **open**.
- **Proved Here (100% Lean 4 Kernel-Verified, Zero Unformalized Bridges)**:
  1. **Quantitative Upper Bound (`Erdos41Cert606.erdos_41_liminf_lt` / `Erdos41Audit.erdos_41_liminf_lt_2269_div_2000`)**:
     For every infinite $A \subseteq \mathbb{N}$ satisfying `NtupleCondition A 3`,
     $$\liminf_{N \to \infty} \frac{|A \cap [1, N]|}{N^{1/3}} < \frac{2269}{2000} = 1.1345.$$
     *(Improves upon the previously published partial upper bound `< 22771/20000 = 1.13855`, while formalizing the entire analytic reduction — dilation, discrete Jensen tangents, signed-sum packing, and common-marginal deficit pooling across strips — directly inside Lean 4.)*
  2. **Qualitative Profile Exclusion (`Erdos41Dyadic.no_density_cubic` / `Erdos41Audit.erdos_41_no_density_cubic`)**:
     No strictly increasing $B_3$ sequence $a : \mathbb{N} \to \mathbb{N}$ satisfies $a_t / t^3 \to c$ even in natural density (`DensityCubic a c`) for any real constant $c \in \mathbb{R}$, with an explicit multiscale bad-rank lower bound (`profile_exclusion_local`).

> **Role of Lean vs. Python**: Every mathematical theorem in `src/*.lean` (375 modules) depends **only** on Lean literals and Mathlib `v4.37.1` (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`). Neither `witness_606.json` nor `verify_all.py` is trusted as a premise by Lean; `verify_all.py` provides an independent dual-checker + literal-equivalence + tamper-rejection audit in ~15 seconds.

---

## 1. Constants & Integer Normalization Ledger (`P606`: 606 blocks × 44 strips)

| Quantity | Integer Scale | Instantiated Value | Lean Module / Positivity Discharge |
|---|---|---|---|
| Rank unit `T`, total ranks `d` | `d = N · T`, `N = 10^7` | `T = 10^13`, `d = 10^20` | `src/Erdos41StripDefs.lean` literals |
| Cap & strip coordinates `X, x, y, lo, hi` | `KX` | `10^8` | `src/Erdos41StripDefs.lean` |
| Forward/reverse tables `A, φ`, target `tn` | `KS` | `10^6`, `tn = 2424348` | `src/Erdos41StripDefs.lean`, `src/Erdos41Cert606.lean` |
| Block masses `ml, mh` | `T / 10^6` | `10^7` | `src/Erdos41StripCheck.lean` (`ms_bd`) |
| Common marginal price `g` (integer) | real price `= g / 5` | `g · 10^13 / (50 · 10^12)` | `src/Erdos41StripSound.lean` (`gb`, `gb_nonneg`) |
| Coupling parameters `λ, u, H, δ` | exact rationals | `λ = 9/50`, `u = 640869/10^6`, `H = 1000`, `δ = 10^-5` | `norm_num` in `src/Erdos41ChunkedRows.lean` |
| Certified pooled lower bound `F` & bound `Q` | exact rationals | `F = 1212169/590000`, `Q = 2269/2000 = 1.1345` | `src/Erdos41Cert606.lean` (`erdos_41_liminf_lt`) |

---

## 2. Line-by-Line Certificate-to-Inequality Mapping Table

*(Directly addresses the mapping table requested in public review `5ufbkv`, tracing every field of `witness_606.json`, every check in `verify_all.py`, and its exact Lean 4 proof counterpart.)*

### 2A. Witness Fields (`witness_606.json`)

| ID | Certificate Field | Mathematical Meaning | Lean 4 Counterpart |
|---|---|---|---|
| W1 | `lam = [9, 50]`, `un = 640869` | Reverse/forward weight $\lambda = 9/50$ and cap parameter $u = 640869/10^6$ | `Erdos41StripDefs` (`vv, s1, s2, hn`), `Erdos41ChunkedRows` |
| W2 | `B[p][0]` (`w`) | Width of rank block $p \in \{0,\dots,605\}$ covering $[E_p, E_{p+1})$ of size $w_p \cdot 10^{13}$ | `Erdos41StripCheck` (`cu, E, wd_eq`), `Erdos41StripCert.sum_blocks` |
| W3 | `B[p][1]` (`X`) | Cube upper envelope $(\pi_d(r) + \delta)^3 \le X_p / 10^8$ for all $r$ in block $p$ | `Erdos41StripCheck.chk_get`, `Erdos41StripSound.good_row` |
| W4 | `B[p][2]` (`g`) | Common rank marginal price vector shared across all 44 strips (enables deficit pooling) | `Erdos41StripSound` (`gb, gp`), `Erdos41Strip.strip_ceiling_ge` |
| W5 | `B[p][3..4]` (`ml, mh`) | Two-sided bounds on discrete fourth-degree telescoping block mass $\sum_{r \in \text{block } p} \alpha_d(r)$ | `Erdos41StripCheck` (`ms_eq, ms_bd`), `Erdos41Strip.cg_eq` |
| W6 | `strips[j][1..2]` (`lo, hi`) | Top-element strip $f_k = c a_k / k^3 \in [\text{lo}_j, \text{hi}_j] / 10^8$ partitioning $[0, 1]$ | `Erdos41ChunkedRows` (`Rows`, `Rows.join`) |
| W7 | `strips[j][0, 3]` (`y, x`) | Compact dual-potential generators defining $A_{pq}$ and $\varphi_{pq}$ via deterministic integer formulas | `Erdos41StripDefs` (`av, vv`), `Erdos41ChunkCheck` (`mkCols, mkRows`) |
| W8 | `tn = 2424348` | Certified scaled row value $tn / 10^6 = 2.424348 \ge F(1+\lambda) + 10^{-5}$ | `Erdos41StripDefs.chkF`, `Erdos41StripSound.good_row` |
| W9 | `F = [1212169, 590000]`, `Q = [2269, 2000]` | Pooled constant $F \approx 2.0545237$ and strict upper bound $Q = 1.1345$ with $F Q^3 > 3$ | `Erdos41ChunkedRows.liminf_lt_of_rows`, `Erdos41Cert606.erdos_41_liminf_lt` |

### 2B. Verifier Checks (`verify_all.py`) & Row-Chunked Kernel Certificates (`K0–K6`, `C0–C17`, `R1–R4`)

| ID | `verify_all.py` Check / Generated Literal | Certified Mathematical Inequality & Lemma Step | Lean 4 Discharge (`src/*.lean`) |
|---|---|---|---|
| C0 | `V0` natural typing & positivity | All witness coordinates are in $\mathbb{N}$ with $LD, UN > 0$ | Structural typing (`Blk`, `List Nat`) |
| C1 | `V1` reverse tangent cap parameter | $\lambda(1 + 2u) \le u^2$ ($50 \cdot 640869^2 - 9 \cdot 10^6(10^6 + 2 \cdot 640869) = 11758050 \ge 0$) | `Erdos41Reverse.rev_tangent`, `Erdos41StripRow.pen_row3` (`norm_num`) |
| C2 | `V2` block cube envelope | $(\pi_d(r) + \delta)^3 \le X_p / 10^8$ on block $p$ | `Erdos41StripDefs.chkB`, `Erdos41StripCheck.chk_get` |
| C3 | `V2` discrete telescoping mass | $ml_p \cdot 10^7 \le \sum_{r \in \text{block } p} \alpha_d(r) \le mh_p \cdot 10^7$ via $Q_4(k) = k(k+1)(k+2)(k+3)$ | `Erdos41D4`, `Erdos41StripCheck` (`ms_eq, ms_bd`) |
| C4 | `V2` marginal boundedness | $|g_r| \le 10^{50}$ ($g_p \le 10^{40}$) | `Erdos41StripSound.gb_le` |
| C5 | `V2` exact rank partition | Blocks partition $\{0, \dots, d-1\}$ without gap or overlap ($\sum w_p = 10^7$) | `Erdos41StripCheck` (`chk_end, E_end`), `Erdos41Cert606Base.hB` |
| C6 | `V3` strip interval coverage | $\text{lo}_0 = 0$, $\text{hi}_j = \text{lo}_{j+1}$, $\text{hi}_{43} = 10^8$ covering all $f \in (0, 1]$ | `Erdos41Cert606` (`r0 .. r43` via `Rows.join`) |
| C8 | `C8` forward tangent bound | $0 \le A_{pq} = \lfloor 10^{14} / \max(y + x_p - x_q, 200000)\rfloor / 10^6 \le 500$ | `Erdos41StripDefs.av`, `Erdos41StripCheck.av_le` |
| C9 | `C9` four-way reverse `Adm` cap | $0 \le \varphi_{pq} \le H$ and $\varphi_{pq} \cdot u \cdot \min(X_p, X_q, (X_p + X_q - f)_+, f) \le 1$ on strip $j$ | `Erdos41StripDefs.vv`, `Erdos41StripCheck` (`vv_le, vv_cap, vv_symm`) |
| K1–K2 | `Erdos41Cert606S<j>D` & `S<j>C<c>` | Precomputed column (`mkCols`) and 101-row slice (`mkRows`) lists equal witness formulas | `cc_j`, `rc_{j,c}` by kernel `rfl` / `decide` |
| K3–K4 | Packed 101-row chunk evaluation | Bit-packed row evaluation unpacks partial sums $(S_{1,c}, S_{2,c}, S_{4,c})$ without carry ($\sum w_p \le 10^7$) | `Erdos41ChunkSound` (`cell_eq, unpack, row_eq, chunk_sound, seg_of_chunk`) |
| K5–K6 | 6-chunk strip assembly (`0..606`) | Joining 6 slices of 101 rows yields full strip sums $(S_1, S_2, S_4)$ and `st_j : chkS tn y lo hi B x_j = true` | `Erdos41ChunkCheck.Seg.join`, `Erdos41ChunkSound.chkS_of_seg` |
| C10–C13 | `S1, S2, S3, S4` accounting | Linear gain $2\sum A + \lambda\sum\varphi$ (`S1`), quadratic tangent cost (`S2`), common-price credit (`S3`), mismatch hinge (`S4`) | `Erdos41StripCert` (`val_ge, Gw_ge`), `Erdos41StripSound.good_row` |
| C14 | `V4` affine strip endpoint check | Affine linearity of strip lower bound in $f \in [\text{lo}_j, \text{hi}_j]/10^8$ certified at both endpoints (min residual `4.322e35 >= 0` across 88 endpoints) | `Erdos41StripDefs.chkF`, `Erdos41StripSound.good_row` |
| C15–C16 | `V5 / V5b` diagonal & `Pn` slack | Diagonal + $\lambda P_n \le 10^{-5}$ and $F(1+\lambda) + 10^{-5} \le tn / 10^6$ (exact equality at $F = 1212169/590000$) | `Erdos41StripSound.good_row`, `Erdos41ChunkedRows` |
| R1–R4 / C17 | `V6` final strict threshold | $3540000 \cdot 2000^3 + 10 \cdot 2269^3 < 2424348 \cdot 2269^3$ (margin `222,199,530,842`), giving $F Q^3 - 3 = \frac{111099765421}{4720000000000000} > 0 \implies \liminf \le (3/F)^{1/3} < \frac{2269}{2000}$ | `Erdos41ChunkedRows.liminf_lt_of_rows`, `Erdos41Strip.strip_liminf`, `Erdos41Cert606.erdos_41_liminf_lt` |

---

## 3. Formalized Analytic Chain Inside `src/` (Zero Paper Gap)

Every analytic step that previously required human paper inspection is formally proved inside `src/`:
1. **Asymptotic trial reduction** (`src/Erdos41ZeroBridge.lean`): `eventual_cubic` and `liminf_le_of_trials` connect $\liminf_{N\to\infty} |A \cap [1,N]| / N^{1/3}$ directly to eventual rank growth $a_j \ge c^{-3} j^3$.
2. **$B_3$ signed-sum injectivity & harmonic packing** (`src/Erdos41ZeroBridge.lean`, `src/Erdos41Reverse.lean`): `NtupleCondition A 3` implies injectivity of forward $(2,1)$ and reverse signed sums (`sv_injOn`, `rv_injOn`, `fpos_injOn`, `zero_card`), yielding the discrete harmonic sum ceiling (`packing_rev`).
3. **Discrete Jensen / reciprocal tangent minorants** (`src/Erdos41StripRow.lean`, `src/Erdos41Strip.lean`): `fwd_row_gen` (forward rational tangent) and `pen_row3` (four-way capped reverse tangent under $\lambda(1+2u) \le u^2$) combine into `row_total`.
4. **Discrete Fubini / fourth-degree telescoping coupling & common-marginal deficit pooling** (`src/Erdos41D4.lean`, `src/Erdos41StripBase.lean`, `src/Erdos41Strip.lean`): exact discrete telescoping weights $w_j = \frac{1}{j(j+1)(j+2)(j+3)}$ (`common_marginal_loc`, `U_cube_le`) pool deficits across all 44 top-element strips using a single shared marginal vector $g$, establishing `strip_ceiling_ge` ($F \le 3C$) and `strip_liminf` ($\liminf \le (3/F)^{1/3}$).

---

## 4. External Theorems Ledger

| Paper (Authors, Year, ID) | Exact Numbered Statement | Required Parameter Range | Our Instantiated Parameters |
|---|---|---|---|
| *None* | **Zero external theorems used — 100% elementary / Lean 4 (`v4.37.1`) with Mathlib (`v4.37.1`)** | N/A | N/A |

All theorem dependencies reduce strictly to Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), verified via `#print axioms` in `src/AxiomAudit.lean`.
