import Erdos41ChunkedRows
import Erdos41Cert606S0
import Erdos41Cert606S1
import Erdos41Cert606S2
import Erdos41Cert606S3
import Erdos41Cert606S4
import Erdos41Cert606S5
import Erdos41Cert606S6
import Erdos41Cert606S7
import Erdos41Cert606S8
import Erdos41Cert606S9
import Erdos41Cert606S10
import Erdos41Cert606S11
import Erdos41Cert606S12
import Erdos41Cert606S13
import Erdos41Cert606S14
import Erdos41Cert606S15
import Erdos41Cert606S16
import Erdos41Cert606S17
import Erdos41Cert606S18
import Erdos41Cert606S19
import Erdos41Cert606S20
import Erdos41Cert606S21
import Erdos41Cert606S22
import Erdos41Cert606S23
import Erdos41Cert606S24
import Erdos41Cert606S25
import Erdos41Cert606S26
import Erdos41Cert606S27
import Erdos41Cert606S28
import Erdos41Cert606S29
import Erdos41Cert606S30
import Erdos41Cert606S31
import Erdos41Cert606S32
import Erdos41Cert606S33
import Erdos41Cert606S34
import Erdos41Cert606S35
import Erdos41Cert606S36
import Erdos41Cert606S37
import Erdos41Cert606S38
import Erdos41Cert606S39
import Erdos41Cert606S40
import Erdos41Cert606S41
import Erdos41Cert606S42
import Erdos41Cert606S43

/-!
# Erdős Problem #41: 606 rank blocks, 44 strips, target `tn = 2424348` (`liminf < 2269/2000`)
PARTIAL result (an upper bound); it does not settle `erdos_41`.
-/

open Filter Set Erdos41ZeroBridge Erdos41StripCheck Erdos41ChunkedRows

namespace Erdos41Cert606

theorem r0 : Rows 2424348 B 0 81668956 := Rows.of_chk hB st0
theorem r1 : Rows 2424348 B 0 86454106 := r0.join (Rows.of_chk hB st1)
theorem r2 : Rows 2424348 B 0 88610215 := r1.join (Rows.of_chk hB st2)
theorem r3 : Rows 2424348 B 0 89838375 := r2.join (Rows.of_chk hB st3)
theorem r4 : Rows 2424348 B 0 90636150 := r3.join (Rows.of_chk hB st4)
theorem r5 : Rows 2424348 B 0 91200495 := r4.join (Rows.of_chk hB st5)
theorem r6 : Rows 2424348 B 0 91624450 := r5.join (Rows.of_chk hB st6)
theorem r7 : Rows 2424348 B 0 91957621 := r6.join (Rows.of_chk hB st7)
theorem r8 : Rows 2424348 B 0 92228917 := r7.join (Rows.of_chk hB st8)
theorem r9 : Rows 2424348 B 0 92456411 := r8.join (Rows.of_chk hB st9)
theorem r10 : Rows 2424348 B 0 92651562 := r9.join (Rows.of_chk hB st10)
theorem r11 : Rows 2424348 B 0 92822296 := r10.join (Rows.of_chk hB st11)
theorem r12 : Rows 2424348 B 0 92974231 := r11.join (Rows.of_chk hB st12)
theorem r13 : Rows 2424348 B 0 93111314 := r12.join (Rows.of_chk hB st13)
theorem r14 : Rows 2424348 B 0 93236677 := r13.join (Rows.of_chk hB st14)
theorem r15 : Rows 2424348 B 0 93352604 := r14.join (Rows.of_chk hB st15)
theorem r16 : Rows 2424348 B 0 93460894 := r15.join (Rows.of_chk hB st16)
theorem r17 : Rows 2424348 B 0 93563163 := r16.join (Rows.of_chk hB st17)
theorem r18 : Rows 2424348 B 0 93660661 := r17.join (Rows.of_chk hB st18)
theorem r19 : Rows 2424348 B 0 93754416 := r18.join (Rows.of_chk hB st19)
theorem r20 : Rows 2424348 B 0 93845396 := r19.join (Rows.of_chk hB st20)
theorem r21 : Rows 2424348 B 0 93934475 := r20.join (Rows.of_chk hB st21)
theorem r22 : Rows 2424348 B 0 94022285 := r21.join (Rows.of_chk hB st22)
theorem r23 : Rows 2424348 B 0 94109788 := r22.join (Rows.of_chk hB st23)
theorem r24 : Rows 2424348 B 0 94197391 := r23.join (Rows.of_chk hB st24)
theorem r25 : Rows 2424348 B 0 94286168 := r24.join (Rows.of_chk hB st25)
theorem r26 : Rows 2424348 B 0 94376726 := r25.join (Rows.of_chk hB st26)
theorem r27 : Rows 2424348 B 0 94469788 := r26.join (Rows.of_chk hB st27)
theorem r28 : Rows 2424348 B 0 94566596 := r27.join (Rows.of_chk hB st28)
theorem r29 : Rows 2424348 B 0 94667864 := r28.join (Rows.of_chk hB st29)
theorem r30 : Rows 2424348 B 0 94775235 := r29.join (Rows.of_chk hB st30)
theorem r31 : Rows 2424348 B 0 94890036 := r30.join (Rows.of_chk hB st31)
theorem r32 : Rows 2424348 B 0 95014241 := r31.join (Rows.of_chk hB st32)
theorem r33 : Rows 2424348 B 0 95150341 := r32.join (Rows.of_chk hB st33)
theorem r34 : Rows 2424348 B 0 95301503 := r33.join (Rows.of_chk hB st34)
theorem r35 : Rows 2424348 B 0 95471863 := r34.join (Rows.of_chk hB st35)
theorem r36 : Rows 2424348 B 0 95667738 := r35.join (Rows.of_chk hB st36)
theorem r37 : Rows 2424348 B 0 95897370 := r36.join (Rows.of_chk hB st37)
theorem r38 : Rows 2424348 B 0 96173384 := r37.join (Rows.of_chk hB st38)
theorem r39 : Rows 2424348 B 0 96515706 := r38.join (Rows.of_chk hB st39)
theorem r40 : Rows 2424348 B 0 96957436 := r39.join (Rows.of_chk hB st40)
theorem r41 : Rows 2424348 B 0 97559867 := r40.join (Rows.of_chk hB st41)
theorem r42 : Rows 2424348 B 0 98450430 := r41.join (Rows.of_chk hB st42)
theorem r43 : Rows 2424348 B 0 100000000 := r42.join (Rows.of_chk hB st43)

/-- `liminf |A ∩ [1,N]| / N^(1/3) < 2269/2000 = 1.1345` from `NtupleCondition A 3`. -/
theorem erdos_41_liminf_lt (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) < 2269 / 2000 := by
  have h := liminf_lt_of_rows hB r43 (p := 2269) (m := 2000) (by norm_num) (by norm_num) A h_triple h_infinite
  exact_mod_cast h

end Erdos41Cert606

#check @Erdos41Cert606.erdos_41_liminf_lt
#print axioms Erdos41Cert606.erdos_41_liminf_lt
