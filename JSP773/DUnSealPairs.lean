/-
Appendix D, §4.1 → the interface: the 410 unequal-length pairs, one theorem each.

Machine-written by `tools/gen_unseal_lean.py` from `DChainWire.lean`.  Each theorem takes
exactly the per-record exclusions its `wired_{k}_{l}` takes, in the same order, and returns
`IsEmpty (OnePoleData k ℓ)`.  The step from the wired exit to `IsEmpty` is `DUnSeal`'s
`onePole_wired`, which is where the grid change, the `K → ℂ` transfer and conditions (1)/(3)
of Appendix A live; here there is nothing but the pair's own numerals.

`hlo`/`hhi` are discharged by `omega` from the three facts `onePole_wired` hands over
(`deg F < deg G`, `(k-1) deg F ≤ ℓ deg G`, `(ℓ-1) deg G < k deg F`): per pair they are the
same inequalities in lowest terms.  If `omega` ever fails here, the pair's orientation or the
strictness of its left end is wrong — do not repair it by swapping `f` and `g`.
-/
import JSP773.DUnSeal
import JSP773.DChainWire

noncomputable section

namespace JSP773.DUnSeal

open Polynomial JSP773.DSec1 JSP773.DChain

/-- `(4,3)`: 13 links. -/
theorem isEmpty_onePoleData_4_3
    (E0 : SmallIdExcl ℂ Recs.s0) (E1 : SmallIdExcl ℂ Recs.s1) (E2 : SmallIdExcl ℂ Recs.s2)
    (E3 : SmallIdExcl ℂ Recs.s3) (E4 : SmallIdExcl ℂ Recs.s4) (E5 : SmallIdExcl ℂ Recs.s5)
    (E6 : SmallIdExcl ℂ Recs.s6) (E7 : SmallIdExcl ℂ Recs.s7) (E8 : SmallIdExcl ℂ Recs.s8)
    (E9 : SmallIdExcl ℂ Recs.s9) (E10 : SmallIdExcl ℂ Recs.s10) (E11 : SmallIdExcl ℂ Recs.s11)
    (E12 : SmallIdExcl ℂ Recs.s12) :
    IsEmpty (OnePoleData 4 3) :=
  onePole_wired (A := 3) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_4_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 hf hg hlone (by omega) (by omega))

/-- `(5,3)`: 6 links. -/
theorem isEmpty_onePoleData_5_3
    (E0 : SmallIdExcl ℂ Recs.s13) (E1 : SmallIdExcl ℂ Recs.s14) (E2 : SmallIdExcl ℂ Recs.s15)
    (E3 : SmallIdExcl ℂ Recs.s16) (E4 : SmallIdExcl ℂ Recs.s17) (E5 : SmallIdExcl ℂ Recs.s18) :
    IsEmpty (OnePoleData 5 3) :=
  onePole_wired (A := 4) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_5_3 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(5,4)`: 5 links. -/
theorem isEmpty_onePoleData_5_4
    (E0 : SmallIdExcl ℂ Recs.s121) (E1 : SmallIdExcl ℂ Recs.s122) (E2 : SmallIdExcl ℂ Recs.s123)
    (E3 : SmallIdExcl ℂ Recs.s124) (E4 : SmallIdExcl ℂ Recs.s125) :
    IsEmpty (OnePoleData 5 4) :=
  onePole_wired (A := 4) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_5_4 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(6,3)`: 6 links. -/
theorem isEmpty_onePoleData_6_3
    (E0 : SmallIdExcl ℂ Recs.s19) (E1 : SmallIdExcl ℂ Recs.s20) (E2 : SmallIdExcl ℂ Recs.s21)
    (E3 : SmallIdExcl ℂ Recs.s22) (E4 : SmallIdExcl ℂ Recs.s23) (E5 : SmallIdExcl ℂ Recs.s24) :
    IsEmpty (OnePoleData 6 3) :=
  onePole_wired (A := 5) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_6_3 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(6,4)`: 14 links. -/
theorem isEmpty_onePoleData_6_4
    (E0 : SmallIdExcl ℂ Recs.s126) (E1 : RankExcl ℂ Recs.r0) (E2 : SmallIdExcl ℂ Recs.s127)
    (E3 : RankExcl ℂ Recs.r1) (E4 : SmallIdExcl ℂ Recs.s128) (E5 : SmallIdExcl ℂ Recs.s129)
    (E6 : SmallIdExcl ℂ Recs.s130) (E7 : SmallIdExcl ℂ Recs.s131) (E8 : SmallIdExcl ℂ Recs.s132)
    (E9 : SmallIdExcl ℂ Recs.s133) (E10 : SmallIdExcl ℂ Recs.s134) (E11 : SmallIdExcl ℂ Recs.s135)
    (E12 : SmallIdExcl ℂ Recs.s136) (E13 : SmallIdExcl ℂ Recs.s137) :
    IsEmpty (OnePoleData 6 4) :=
  onePole_wired (A := 5) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_6_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 hf hg hlone (by omega) (by omega))

/-- `(6,5)`: 3 links. -/
theorem isEmpty_onePoleData_6_5
    (E0 : RankExcl ℂ Recs.r748) (E1 : RankExcl ℂ Recs.r749) (E2 : RankExcl ℂ Recs.r750) :
    IsEmpty (OnePoleData 6 5) :=
  onePole_wired (A := 5) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_6_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(7,3)`: 18 links. -/
theorem isEmpty_onePoleData_7_3
    (E0 : SmallIdExcl ℂ Recs.s25) (E1 : SmallIdExcl ℂ Recs.s26) (E2 : SmallIdExcl ℂ Recs.s27)
    (E3 : SmallIdExcl ℂ Recs.s28) (E4 : SmallIdExcl ℂ Recs.s29) (E5 : SmallIdExcl ℂ Recs.s30)
    (E6 : SmallIdExcl ℂ Recs.s31) (E7 : SmallIdExcl ℂ Recs.s32) (E8 : SmallIdExcl ℂ Recs.s33)
    (E9 : SmallIdExcl ℂ Recs.s34) (E10 : SmallIdExcl ℂ Recs.s35) (E11 : SmallIdExcl ℂ Recs.s36)
    (E12 : SmallIdExcl ℂ Recs.s37) (E13 : SmallIdExcl ℂ Recs.s38) (E14 : SmallIdExcl ℂ Recs.s39)
    (E15 : SmallIdExcl ℂ Recs.s40) (E16 : SmallIdExcl ℂ Recs.s41) (E17 : SmallIdExcl ℂ Recs.s42) :
    IsEmpty (OnePoleData 7 3) :=
  onePole_wired (A := 6) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_7_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 hf hg hlone (by omega) (by omega))

/-- `(7,4)`: 10 links. -/
theorem isEmpty_onePoleData_7_4
    (E0 : SmallIdExcl ℂ Recs.s138) (E1 : RankExcl ℂ Recs.r2) (E2 : SmallIdExcl ℂ Recs.s139)
    (E3 : RankExcl ℂ Recs.r3) (E4 : SmallIdExcl ℂ Recs.s140) (E5 : RankExcl ℂ Recs.r4)
    (E6 : RankExcl ℂ Recs.r5) (E7 : RankExcl ℂ Recs.r6) (E8 : SmallIdExcl ℂ Recs.s141)
    (E9 : RankExcl ℂ Recs.r7) :
    IsEmpty (OnePoleData 7 4) :=
  onePole_wired (A := 6) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_7_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 hf hg hlone (by omega) (by omega))

/-- `(7,5)`: 5 links. -/
theorem isEmpty_onePoleData_7_5
    (E0 : RankExcl ℂ Recs.r751) (E1 : RankExcl ℂ Recs.r752) (E2 : RankExcl ℂ Recs.r753)
    (E3 : RankExcl ℂ Recs.r754) (E4 : RankExcl ℂ Recs.r755) :
    IsEmpty (OnePoleData 7 5) :=
  onePole_wired (A := 6) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_7_5 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(7,6)`: 2 links. -/
theorem isEmpty_onePoleData_7_6
    (E0 : RankExcl ℂ Recs.r876) (E1 : RankExcl ℂ Recs.r877) :
    IsEmpty (OnePoleData 7 6) :=
  onePole_wired (A := 6) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_7_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(8,3)`: 18 links. -/
theorem isEmpty_onePoleData_8_3
    (E0 : SmallIdExcl ℂ Recs.s43) (E1 : RankExcl ℂ Recs.r975) (E2 : SmallIdExcl ℂ Recs.s44)
    (E3 : SmallIdExcl ℂ Recs.s45) (E4 : SmallIdExcl ℂ Recs.s46) (E5 : SmallIdExcl ℂ Recs.s47)
    (E6 : SmallIdExcl ℂ Recs.s48) (E7 : SmallIdExcl ℂ Recs.s49) (E8 : SmallIdExcl ℂ Recs.s50)
    (E9 : SmallIdExcl ℂ Recs.s51) (E10 : SmallIdExcl ℂ Recs.s52) (E11 : SmallIdExcl ℂ Recs.s53)
    (E12 : SmallIdExcl ℂ Recs.s54) (E13 : SmallIdExcl ℂ Recs.s55) (E14 : SmallIdExcl ℂ Recs.s56)
    (E15 : SmallIdExcl ℂ Recs.s57) (E16 : SmallIdExcl ℂ Recs.s58) (E17 : SmallIdExcl ℂ Recs.s59) :
    IsEmpty (OnePoleData 8 3) :=
  onePole_wired (A := 7) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_8_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 hf hg hlone (by omega) (by omega))

/-- `(8,4)`: 6 links. -/
theorem isEmpty_onePoleData_8_4
    (E0 : RankExcl ℂ Recs.r8) (E1 : RankExcl ℂ Recs.r9) (E2 : SmallIdExcl ℂ Recs.s142)
    (E3 : RankExcl ℂ Recs.r10) (E4 : RankExcl ℂ Recs.r11) (E5 : RankExcl ℂ Recs.r12) :
    IsEmpty (OnePoleData 8 4) :=
  onePole_wired (A := 7) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_8_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(8,5)`: 5 links. -/
theorem isEmpty_onePoleData_8_5
    (E0 : RankExcl ℂ Recs.r756) (E1 : RankExcl ℂ Recs.r757) (E2 : RankExcl ℂ Recs.r758)
    (E3 : RankExcl ℂ Recs.r759) (E4 : RankExcl ℂ Recs.r760) :
    IsEmpty (OnePoleData 8 5) :=
  onePole_wired (A := 7) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_8_5 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(8,6)`: 4 links. -/
theorem isEmpty_onePoleData_8_6
    (E0 : RankExcl ℂ Recs.r878) (E1 : RankExcl ℂ Recs.r879) (E2 : RankExcl ℂ Recs.r880)
    (E3 : RankExcl ℂ Recs.r881) :
    IsEmpty (OnePoleData 8 6) :=
  onePole_wired (A := 7) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_8_6 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(8,7)`: 2 links. -/
theorem isEmpty_onePoleData_8_7
    (E0 : RankExcl ℂ Recs.r942) (E1 : RankExcl ℂ Recs.r943) :
    IsEmpty (OnePoleData 8 7) :=
  onePole_wired (A := 7) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_8_7 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(9,3)`: 12 links. -/
theorem isEmpty_onePoleData_9_3
    (E0 : RankExcl ℂ Recs.r976) (E1 : RankExcl ℂ Recs.r977) (E2 : SmallIdExcl ℂ Recs.s60)
    (E3 : SmallIdExcl ℂ Recs.s61) (E4 : SmallIdExcl ℂ Recs.s62) (E5 : SmallIdExcl ℂ Recs.s63)
    (E6 : SmallIdExcl ℂ Recs.s64) (E7 : SmallIdExcl ℂ Recs.s65) (E8 : SmallIdExcl ℂ Recs.s66)
    (E9 : SmallIdExcl ℂ Recs.s67) (E10 : SmallIdExcl ℂ Recs.s68) (E11 : SmallIdExcl ℂ Recs.s69) :
    IsEmpty (OnePoleData 9 3) :=
  onePole_wired (A := 8) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_9_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 hf hg hlone (by omega) (by omega))

/-- `(9,4)`: 7 links. -/
theorem isEmpty_onePoleData_9_4
    (E0 : SmallIdExcl ℂ Recs.s143) (E1 : RankExcl ℂ Recs.r13) (E2 : RankExcl ℂ Recs.r14)
    (E3 : RankExcl ℂ Recs.r15) (E4 : RankExcl ℂ Recs.r16) (E5 : RankExcl ℂ Recs.r17)
    (E6 : RankExcl ℂ Recs.r18) :
    IsEmpty (OnePoleData 9 4) :=
  onePole_wired (A := 8) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_9_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(9,5)`: 3 links. -/
theorem isEmpty_onePoleData_9_5
    (E0 : RankExcl ℂ Recs.r761) (E1 : RankExcl ℂ Recs.r762) (E2 : RankExcl ℂ Recs.r763) :
    IsEmpty (OnePoleData 9 5) :=
  onePole_wired (A := 8) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_9_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(9,6)`: 3 links. -/
theorem isEmpty_onePoleData_9_6
    (E0 : RankExcl ℂ Recs.r882) (E1 : RankExcl ℂ Recs.r883) (E2 : RankExcl ℂ Recs.r884) :
    IsEmpty (OnePoleData 9 6) :=
  onePole_wired (A := 8) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_9_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(9,7)`: 3 links. -/
theorem isEmpty_onePoleData_9_7
    (E0 : RankExcl ℂ Recs.r944) (E1 : RankExcl ℂ Recs.r945) (E2 : RankExcl ℂ Recs.r946) :
    IsEmpty (OnePoleData 9 7) :=
  onePole_wired (A := 8) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_9_7 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(9,8)`: 1 links. -/
theorem isEmpty_onePoleData_9_8
    (E0 : RankExcl ℂ Recs.r961) :
    IsEmpty (OnePoleData 9 8) :=
  onePole_wired (A := 8) (B := 7) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_9_8 E0 hf hg hlone (by omega) (by omega))

/-- `(10,3)`: 18 links. -/
theorem isEmpty_onePoleData_10_3
    (E0 : SmallIdExcl ℂ Recs.s70) (E1 : RankExcl ℂ Recs.r978) (E2 : SmallIdExcl ℂ Recs.s71)
    (E3 : RankExcl ℂ Recs.r979) (E4 : SmallIdExcl ℂ Recs.s72) (E5 : RankExcl ℂ Recs.r980)
    (E6 : SmallIdExcl ℂ Recs.s73) (E7 : SmallIdExcl ℂ Recs.s74) (E8 : SmallIdExcl ℂ Recs.s75)
    (E9 : SmallIdExcl ℂ Recs.s76) (E10 : SmallIdExcl ℂ Recs.s77) (E11 : SmallIdExcl ℂ Recs.s78)
    (E12 : SmallIdExcl ℂ Recs.s79) (E13 : SmallIdExcl ℂ Recs.s80) (E14 : SmallIdExcl ℂ Recs.s81)
    (E15 : SmallIdExcl ℂ Recs.s82) (E16 : SmallIdExcl ℂ Recs.s83) (E17 : SmallIdExcl ℂ Recs.s84) :
    IsEmpty (OnePoleData 10 3) :=
  onePole_wired (A := 9) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_10_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 hf hg hlone (by omega) (by omega))

/-- `(10,4)`: 3 links. -/
theorem isEmpty_onePoleData_10_4
    (E0 : RankExcl ℂ Recs.r19) (E1 : RankExcl ℂ Recs.r20) (E2 : RankExcl ℂ Recs.r21) :
    IsEmpty (OnePoleData 10 4) :=
  onePole_wired (A := 9) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_10_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(10,5)`: 3 links. -/
theorem isEmpty_onePoleData_10_5
    (E0 : RankExcl ℂ Recs.r764) (E1 : RankExcl ℂ Recs.r765) (E2 : RankExcl ℂ Recs.r766) :
    IsEmpty (OnePoleData 10 5) :=
  onePole_wired (A := 9) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_10_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(10,6)`: 3 links. -/
theorem isEmpty_onePoleData_10_6
    (E0 : RankExcl ℂ Recs.r885) (E1 : RankExcl ℂ Recs.r886) (E2 : RankExcl ℂ Recs.r887) :
    IsEmpty (OnePoleData 10 6) :=
  onePole_wired (A := 9) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_10_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(10,7)`: 2 links. -/
theorem isEmpty_onePoleData_10_7
    (E0 : RankExcl ℂ Recs.r947) (E1 : RankExcl ℂ Recs.r948) :
    IsEmpty (OnePoleData 10 7) :=
  onePole_wired (A := 9) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_10_7 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(10,8)`: 3 links. -/
theorem isEmpty_onePoleData_10_8
    (E0 : RankExcl ℂ Recs.r962) (E1 : RankExcl ℂ Recs.r963) (E2 : RankExcl ℂ Recs.r964) :
    IsEmpty (OnePoleData 10 8) :=
  onePole_wired (A := 9) (B := 7) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_10_8 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(10,9)`: 1 links. -/
theorem isEmpty_onePoleData_10_9
    (E0 : RankExcl ℂ Recs.r974) :
    IsEmpty (OnePoleData 10 9) :=
  onePole_wired (A := 9) (B := 8) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_10_9 E0 hf hg hlone (by omega) (by omega))

/-- `(11,3)`: 25 links. -/
theorem isEmpty_onePoleData_11_3
    (E0 : RankExcl ℂ Recs.r981) (E1 : SmallIdExcl ℂ Recs.s85) (E2 : RankExcl ℂ Recs.r982)
    (E3 : SmallIdExcl ℂ Recs.s86) (E4 : RankExcl ℂ Recs.r983) (E5 : SmallIdExcl ℂ Recs.s87)
    (E6 : RankExcl ℂ Recs.r984) (E7 : SmallIdExcl ℂ Recs.s88) (E8 : RankExcl ℂ Recs.r985)
    (E9 : RankExcl ℂ Recs.r986) (E10 : SmallIdExcl ℂ Recs.s98) (E11 : RankExcl ℂ Recs.r987)
    (E12 : RankExcl ℂ Recs.r988) (E13 : SmallIdExcl ℂ Recs.s89) (E14 : RankExcl ℂ Recs.r989)
    (E15 : SmallIdExcl ℂ Recs.s90) (E16 : RankExcl ℂ Recs.r990) (E17 : SmallIdExcl ℂ Recs.s91)
    (E18 : RankExcl ℂ Recs.r991) (E19 : SmallIdExcl ℂ Recs.s92) (E20 : SmallIdExcl ℂ Recs.s93)
    (E21 : SmallIdExcl ℂ Recs.s94) (E22 : SmallIdExcl ℂ Recs.s95) (E23 : SmallIdExcl ℂ Recs.s96)
    (E24 : SmallIdExcl ℂ Recs.s97) :
    IsEmpty (OnePoleData 11 3) :=
  onePole_wired (A := 10) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_11_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 hf hg hlone (by omega) (by omega))

/-- `(11,4)`: 3 links. -/
theorem isEmpty_onePoleData_11_4
    (E0 : RankExcl ℂ Recs.r22) (E1 : RankExcl ℂ Recs.r23) (E2 : RankExcl ℂ Recs.r24) :
    IsEmpty (OnePoleData 11 4) :=
  onePole_wired (A := 10) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_11_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(11,5)`: 3 links. -/
theorem isEmpty_onePoleData_11_5
    (E0 : RankExcl ℂ Recs.r767) (E1 : RankExcl ℂ Recs.r768) (E2 : RankExcl ℂ Recs.r769) :
    IsEmpty (OnePoleData 11 5) :=
  onePole_wired (A := 10) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_11_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(11,6)`: 4 links. -/
theorem isEmpty_onePoleData_11_6
    (E0 : RankExcl ℂ Recs.r888) (E1 : RankExcl ℂ Recs.r889) (E2 : RankExcl ℂ Recs.r890)
    (E3 : RankExcl ℂ Recs.r891) :
    IsEmpty (OnePoleData 11 6) :=
  onePole_wired (A := 10) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_11_6 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(11,7)`: 4 links. -/
theorem isEmpty_onePoleData_11_7
    (E0 : RankExcl ℂ Recs.r949) (E1 : RankExcl ℂ Recs.r950) (E2 : RankExcl ℂ Recs.r951)
    (E3 : RankExcl ℂ Recs.r952) :
    IsEmpty (OnePoleData 11 7) :=
  onePole_wired (A := 10) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_11_7 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(11,8)`: 2 links. -/
theorem isEmpty_onePoleData_11_8
    (E0 : RankExcl ℂ Recs.r965) (E1 : RankExcl ℂ Recs.r966) :
    IsEmpty (OnePoleData 11 8) :=
  onePole_wired (A := 10) (B := 7) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_11_8 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(12,3)`: 9 links. -/
theorem isEmpty_onePoleData_12_3
    (E0 : RankExcl ℂ Recs.r992) (E1 : SmallIdExcl ℂ Recs.s99) (E2 : RankExcl ℂ Recs.r993)
    (E3 : RankExcl ℂ Recs.r994) (E4 : SmallIdExcl ℂ Recs.s100) (E5 : RankExcl ℂ Recs.r995)
    (E6 : RankExcl ℂ Recs.r996) (E7 : SmallIdExcl ℂ Recs.s102) (E8 : SmallIdExcl ℂ Recs.s101) :
    IsEmpty (OnePoleData 12 3) :=
  onePole_wired (A := 11) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_12_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(12,4)`: 3 links. -/
theorem isEmpty_onePoleData_12_4
    (E0 : RankExcl ℂ Recs.r25) (E1 : RankExcl ℂ Recs.r26) (E2 : RankExcl ℂ Recs.r27) :
    IsEmpty (OnePoleData 12 4) :=
  onePole_wired (A := 11) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_12_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(12,5)`: 2 links. -/
theorem isEmpty_onePoleData_12_5
    (E0 : RankExcl ℂ Recs.r770) (E1 : RankExcl ℂ Recs.r771) :
    IsEmpty (OnePoleData 12 5) :=
  onePole_wired (A := 11) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_12_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(12,6)`: 2 links. -/
theorem isEmpty_onePoleData_12_6
    (E0 : RankExcl ℂ Recs.r892) (E1 : RankExcl ℂ Recs.r893) :
    IsEmpty (OnePoleData 12 6) :=
  onePole_wired (A := 11) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_12_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(12,7)`: 2 links. -/
theorem isEmpty_onePoleData_12_7
    (E0 : RankExcl ℂ Recs.r953) (E1 : RankExcl ℂ Recs.r954) :
    IsEmpty (OnePoleData 12 7) :=
  onePole_wired (A := 11) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_12_7 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(12,8)`: 3 links. -/
theorem isEmpty_onePoleData_12_8
    (E0 : RankExcl ℂ Recs.r967) (E1 : RankExcl ℂ Recs.r968) (E2 : RankExcl ℂ Recs.r969) :
    IsEmpty (OnePoleData 12 8) :=
  onePole_wired (A := 11) (B := 7) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_12_8 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(13,3)`: 12 links. -/
theorem isEmpty_onePoleData_13_3
    (E0 : RankExcl ℂ Recs.r997) (E1 : RankExcl ℂ Recs.r998) (E2 : SmallIdExcl ℂ Recs.s103)
    (E3 : RankExcl ℂ Recs.r999) (E4 : SmallIdExcl ℂ Recs.s104) (E5 : RankExcl ℂ Recs.r1000)
    (E6 : SmallIdExcl ℂ Recs.s105) (E7 : RankExcl ℂ Recs.r1001) (E8 : SmallIdExcl ℂ Recs.s106)
    (E9 : SmallIdExcl ℂ Recs.s107) (E10 : SmallIdExcl ℂ Recs.s108) (E11 : SmallIdExcl ℂ Recs.s109) :
    IsEmpty (OnePoleData 13 3) :=
  onePole_wired (A := 12) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_13_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 hf hg hlone (by omega) (by omega))

/-- `(13,4)`: 4 links. -/
theorem isEmpty_onePoleData_13_4
    (E0 : RankExcl ℂ Recs.r28) (E1 : RankExcl ℂ Recs.r29) (E2 : RankExcl ℂ Recs.r30)
    (E3 : RankExcl ℂ Recs.r31) :
    IsEmpty (OnePoleData 13 4) :=
  onePole_wired (A := 12) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_13_4 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(13,5)`: 3 links. -/
theorem isEmpty_onePoleData_13_5
    (E0 : RankExcl ℂ Recs.r772) (E1 : RankExcl ℂ Recs.r773) (E2 : RankExcl ℂ Recs.r774) :
    IsEmpty (OnePoleData 13 5) :=
  onePole_wired (A := 12) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_13_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(13,6)`: 2 links. -/
theorem isEmpty_onePoleData_13_6
    (E0 : RankExcl ℂ Recs.r894) (E1 : RankExcl ℂ Recs.r895) :
    IsEmpty (OnePoleData 13 6) :=
  onePole_wired (A := 12) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_13_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(13,7)`: 2 links. -/
theorem isEmpty_onePoleData_13_7
    (E0 : RankExcl ℂ Recs.r955) (E1 : RankExcl ℂ Recs.r956) :
    IsEmpty (OnePoleData 13 7) :=
  onePole_wired (A := 12) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_13_7 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(14,3)`: 11 links. -/
theorem isEmpty_onePoleData_14_3
    (E0 : RankExcl ℂ Recs.r1002) (E1 : RankExcl ℂ Recs.r1003) (E2 : SmallIdExcl ℂ Recs.s110)
    (E3 : RankExcl ℂ Recs.r1004) (E4 : SmallIdExcl ℂ Recs.s111) (E5 : RankExcl ℂ Recs.r1005)
    (E6 : SmallIdExcl ℂ Recs.s112) (E7 : RankExcl ℂ Recs.r1006) (E8 : SmallIdExcl ℂ Recs.s113)
    (E9 : RankExcl ℂ Recs.r1007) (E10 : RankExcl ℂ Recs.r1008) :
    IsEmpty (OnePoleData 14 3) :=
  onePole_wired (A := 13) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_14_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 hf hg hlone (by omega) (by omega))

/-- `(14,4)`: 3 links. -/
theorem isEmpty_onePoleData_14_4
    (E0 : RankExcl ℂ Recs.r32) (E1 : RankExcl ℂ Recs.r33) (E2 : RankExcl ℂ Recs.r34) :
    IsEmpty (OnePoleData 14 4) :=
  onePole_wired (A := 13) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_14_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(14,5)`: 2 links. -/
theorem isEmpty_onePoleData_14_5
    (E0 : RankExcl ℂ Recs.r775) (E1 : RankExcl ℂ Recs.r776) :
    IsEmpty (OnePoleData 14 5) :=
  onePole_wired (A := 13) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_14_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(14,6)`: 3 links. -/
theorem isEmpty_onePoleData_14_6
    (E0 : RankExcl ℂ Recs.r896) (E1 : RankExcl ℂ Recs.r897) (E2 : RankExcl ℂ Recs.r898) :
    IsEmpty (OnePoleData 14 6) :=
  onePole_wired (A := 13) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_14_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(14,7)`: 2 links. -/
theorem isEmpty_onePoleData_14_7
    (E0 : RankExcl ℂ Recs.r957) (E1 : RankExcl ℂ Recs.r958) :
    IsEmpty (OnePoleData 14 7) :=
  onePole_wired (A := 13) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_14_7 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(15,3)`: 9 links. -/
theorem isEmpty_onePoleData_15_3
    (E0 : RankExcl ℂ Recs.r1009) (E1 : SmallIdExcl ℂ Recs.s114) (E2 : RankExcl ℂ Recs.r1010)
    (E3 : RankExcl ℂ Recs.r1011) (E4 : SmallIdExcl ℂ Recs.s115) (E5 : RankExcl ℂ Recs.r1012)
    (E6 : RankExcl ℂ Recs.r1013) (E7 : SmallIdExcl ℂ Recs.s116) (E8 : RankExcl ℂ Recs.r1014) :
    IsEmpty (OnePoleData 15 3) :=
  onePole_wired (A := 14) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_15_3 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(15,4)`: 3 links. -/
theorem isEmpty_onePoleData_15_4
    (E0 : RankExcl ℂ Recs.r35) (E1 : RankExcl ℂ Recs.r36) (E2 : RankExcl ℂ Recs.r37) :
    IsEmpty (OnePoleData 15 4) :=
  onePole_wired (A := 14) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_15_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(15,5)`: 2 links. -/
theorem isEmpty_onePoleData_15_5
    (E0 : RankExcl ℂ Recs.r777) (E1 : RankExcl ℂ Recs.r778) :
    IsEmpty (OnePoleData 15 5) :=
  onePole_wired (A := 14) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_15_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(15,6)`: 3 links. -/
theorem isEmpty_onePoleData_15_6
    (E0 : RankExcl ℂ Recs.r899) (E1 : RankExcl ℂ Recs.r900) (E2 : RankExcl ℂ Recs.r901) :
    IsEmpty (OnePoleData 15 6) :=
  onePole_wired (A := 14) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_15_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(15,7)`: 2 links. -/
theorem isEmpty_onePoleData_15_7
    (E0 : RankExcl ℂ Recs.r959) (E1 : RankExcl ℂ Recs.r960) :
    IsEmpty (OnePoleData 15 7) :=
  onePole_wired (A := 14) (B := 6) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_15_7 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(15,8)`: 2 links. -/
theorem isEmpty_onePoleData_15_8
    (E0 : RankExcl ℂ Recs.r970) (E1 : RankExcl ℂ Recs.r971) :
    IsEmpty (OnePoleData 15 8) :=
  onePole_wired (A := 14) (B := 7) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_15_8 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(16,3)`: 7 links. -/
theorem isEmpty_onePoleData_16_3
    (E0 : RankExcl ℂ Recs.r1015) (E1 : RankExcl ℂ Recs.r1016) (E2 : RankExcl ℂ Recs.r1017)
    (E3 : RankExcl ℂ Recs.r1018) (E4 : RankExcl ℂ Recs.r1019) (E5 : SmallIdExcl ℂ Recs.s117)
    (E6 : RankExcl ℂ Recs.r1020) :
    IsEmpty (OnePoleData 16 3) :=
  onePole_wired (A := 15) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_16_3 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(16,4)`: 4 links. -/
theorem isEmpty_onePoleData_16_4
    (E0 : RankExcl ℂ Recs.r38) (E1 : RankExcl ℂ Recs.r39) (E2 : RankExcl ℂ Recs.r40)
    (E3 : RankExcl ℂ Recs.r41) :
    IsEmpty (OnePoleData 16 4) :=
  onePole_wired (A := 15) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_16_4 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(16,5)`: 1 links. -/
theorem isEmpty_onePoleData_16_5
    (E0 : RankExcl ℂ Recs.r779) :
    IsEmpty (OnePoleData 16 5) :=
  onePole_wired (A := 15) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_16_5 E0 hf hg hlone (by omega) (by omega))

/-- `(16,6)`: 3 links. -/
theorem isEmpty_onePoleData_16_6
    (E0 : RankExcl ℂ Recs.r902) (E1 : RankExcl ℂ Recs.r903) (E2 : RankExcl ℂ Recs.r904) :
    IsEmpty (OnePoleData 16 6) :=
  onePole_wired (A := 15) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_16_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(16,8)`: 2 links. -/
theorem isEmpty_onePoleData_16_8
    (E0 : RankExcl ℂ Recs.r972) (E1 : RankExcl ℂ Recs.r973) :
    IsEmpty (OnePoleData 16 8) :=
  onePole_wired (A := 15) (B := 7) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_16_8 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(17,3)`: 7 links. -/
theorem isEmpty_onePoleData_17_3
    (E0 : RankExcl ℂ Recs.r1021) (E1 : RankExcl ℂ Recs.r1022) (E2 : RankExcl ℂ Recs.r1023)
    (E3 : SmallIdExcl ℂ Recs.s118) (E4 : RankExcl ℂ Recs.r1024) (E5 : RankExcl ℂ Recs.r1025)
    (E6 : RankExcl ℂ Recs.r1026) :
    IsEmpty (OnePoleData 17 3) :=
  onePole_wired (A := 16) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_17_3 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(17,4)`: 3 links. -/
theorem isEmpty_onePoleData_17_4
    (E0 : RankExcl ℂ Recs.r42) (E1 : RankExcl ℂ Recs.r43) (E2 : RankExcl ℂ Recs.r44) :
    IsEmpty (OnePoleData 17 4) :=
  onePole_wired (A := 16) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_17_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(17,5)`: 3 links. -/
theorem isEmpty_onePoleData_17_5
    (E0 : RankExcl ℂ Recs.r780) (E1 : RankExcl ℂ Recs.r781) (E2 : RankExcl ℂ Recs.r782) :
    IsEmpty (OnePoleData 17 5) :=
  onePole_wired (A := 16) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_17_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(17,6)`: 2 links. -/
theorem isEmpty_onePoleData_17_6
    (E0 : RankExcl ℂ Recs.r905) (E1 : RankExcl ℂ Recs.r906) :
    IsEmpty (OnePoleData 17 6) :=
  onePole_wired (A := 16) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_17_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(18,3)`: 7 links. -/
theorem isEmpty_onePoleData_18_3
    (E0 : RankExcl ℂ Recs.r1027) (E1 : RankExcl ℂ Recs.r1028) (E2 : RankExcl ℂ Recs.r1029)
    (E3 : RankExcl ℂ Recs.r1030) (E4 : RankExcl ℂ Recs.r1031) (E5 : SmallIdExcl ℂ Recs.s119)
    (E6 : RankExcl ℂ Recs.r1032) :
    IsEmpty (OnePoleData 18 3) :=
  onePole_wired (A := 17) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_18_3 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(18,4)`: 3 links. -/
theorem isEmpty_onePoleData_18_4
    (E0 : RankExcl ℂ Recs.r45) (E1 : RankExcl ℂ Recs.r46) (E2 : RankExcl ℂ Recs.r47) :
    IsEmpty (OnePoleData 18 4) :=
  onePole_wired (A := 17) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_18_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(18,5)`: 2 links. -/
theorem isEmpty_onePoleData_18_5
    (E0 : RankExcl ℂ Recs.r783) (E1 : RankExcl ℂ Recs.r784) :
    IsEmpty (OnePoleData 18 5) :=
  onePole_wired (A := 17) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_18_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(18,6)`: 2 links. -/
theorem isEmpty_onePoleData_18_6
    (E0 : RankExcl ℂ Recs.r907) (E1 : RankExcl ℂ Recs.r908) :
    IsEmpty (OnePoleData 18 6) :=
  onePole_wired (A := 17) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_18_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(19,3)`: 7 links. -/
theorem isEmpty_onePoleData_19_3
    (E0 : RankExcl ℂ Recs.r1033) (E1 : RankExcl ℂ Recs.r1034) (E2 : RankExcl ℂ Recs.r1035)
    (E3 : RankExcl ℂ Recs.r1036) (E4 : SmallIdExcl ℂ Recs.s120) (E5 : RankExcl ℂ Recs.r1037)
    (E6 : RankExcl ℂ Recs.r1038) :
    IsEmpty (OnePoleData 19 3) :=
  onePole_wired (A := 18) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_19_3 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(19,4)`: 4 links. -/
theorem isEmpty_onePoleData_19_4
    (E0 : RankExcl ℂ Recs.r48) (E1 : RankExcl ℂ Recs.r49) (E2 : RankExcl ℂ Recs.r50)
    (E3 : RankExcl ℂ Recs.r51) :
    IsEmpty (OnePoleData 19 4) :=
  onePole_wired (A := 18) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_19_4 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(19,5)`: 2 links. -/
theorem isEmpty_onePoleData_19_5
    (E0 : RankExcl ℂ Recs.r785) (E1 : RankExcl ℂ Recs.r786) :
    IsEmpty (OnePoleData 19 5) :=
  onePole_wired (A := 18) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_19_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(19,6)`: 3 links. -/
theorem isEmpty_onePoleData_19_6
    (E0 : RankExcl ℂ Recs.r909) (E1 : RankExcl ℂ Recs.r910) (E2 : RankExcl ℂ Recs.r911) :
    IsEmpty (OnePoleData 19 6) :=
  onePole_wired (A := 18) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_19_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(20,3)`: 6 links. -/
theorem isEmpty_onePoleData_20_3
    (E0 : RankExcl ℂ Recs.r1039) (E1 : RankExcl ℂ Recs.r1040) (E2 : RankExcl ℂ Recs.r1041)
    (E3 : RankExcl ℂ Recs.r1042) (E4 : RankExcl ℂ Recs.r1043) (E5 : RankExcl ℂ Recs.r1044) :
    IsEmpty (OnePoleData 20 3) :=
  onePole_wired (A := 19) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_20_3 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(20,4)`: 3 links. -/
theorem isEmpty_onePoleData_20_4
    (E0 : RankExcl ℂ Recs.r52) (E1 : RankExcl ℂ Recs.r53) (E2 : RankExcl ℂ Recs.r54) :
    IsEmpty (OnePoleData 20 4) :=
  onePole_wired (A := 19) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_20_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(20,5)`: 2 links. -/
theorem isEmpty_onePoleData_20_5
    (E0 : RankExcl ℂ Recs.r787) (E1 : RankExcl ℂ Recs.r788) :
    IsEmpty (OnePoleData 20 5) :=
  onePole_wired (A := 19) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_20_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(20,6)`: 2 links. -/
theorem isEmpty_onePoleData_20_6
    (E0 : RankExcl ℂ Recs.r912) (E1 : RankExcl ℂ Recs.r913) :
    IsEmpty (OnePoleData 20 6) :=
  onePole_wired (A := 19) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_20_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(21,3)`: 5 links. -/
theorem isEmpty_onePoleData_21_3
    (E0 : RankExcl ℂ Recs.r1045) (E1 : RankExcl ℂ Recs.r1046) (E2 : RankExcl ℂ Recs.r1047)
    (E3 : RankExcl ℂ Recs.r1048) (E4 : RankExcl ℂ Recs.r1049) :
    IsEmpty (OnePoleData 21 3) :=
  onePole_wired (A := 20) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_21_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(21,4)`: 2 links. -/
theorem isEmpty_onePoleData_21_4
    (E0 : RankExcl ℂ Recs.r55) (E1 : RankExcl ℂ Recs.r56) :
    IsEmpty (OnePoleData 21 4) :=
  onePole_wired (A := 20) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_21_4 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(21,5)`: 3 links. -/
theorem isEmpty_onePoleData_21_5
    (E0 : RankExcl ℂ Recs.r789) (E1 : RankExcl ℂ Recs.r790) (E2 : RankExcl ℂ Recs.r791) :
    IsEmpty (OnePoleData 21 5) :=
  onePole_wired (A := 20) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_21_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(21,6)`: 3 links. -/
theorem isEmpty_onePoleData_21_6
    (E0 : RankExcl ℂ Recs.r914) (E1 : RankExcl ℂ Recs.r915) (E2 : RankExcl ℂ Recs.r916) :
    IsEmpty (OnePoleData 21 6) :=
  onePole_wired (A := 20) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_21_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(22,3)`: 6 links. -/
theorem isEmpty_onePoleData_22_3
    (E0 : RankExcl ℂ Recs.r1050) (E1 : RankExcl ℂ Recs.r1051) (E2 : RankExcl ℂ Recs.r1052)
    (E3 : RankExcl ℂ Recs.r1053) (E4 : RankExcl ℂ Recs.r1054) (E5 : RankExcl ℂ Recs.r1055) :
    IsEmpty (OnePoleData 22 3) :=
  onePole_wired (A := 21) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_22_3 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(22,4)`: 5 links. -/
theorem isEmpty_onePoleData_22_4
    (E0 : RankExcl ℂ Recs.r57) (E1 : RankExcl ℂ Recs.r58) (E2 : RankExcl ℂ Recs.r59)
    (E3 : RankExcl ℂ Recs.r60) (E4 : RankExcl ℂ Recs.r61) :
    IsEmpty (OnePoleData 22 4) :=
  onePole_wired (A := 21) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_22_4 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(22,5)`: 3 links. -/
theorem isEmpty_onePoleData_22_5
    (E0 : RankExcl ℂ Recs.r792) (E1 : RankExcl ℂ Recs.r793) (E2 : RankExcl ℂ Recs.r794) :
    IsEmpty (OnePoleData 22 5) :=
  onePole_wired (A := 21) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_22_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(22,6)`: 2 links. -/
theorem isEmpty_onePoleData_22_6
    (E0 : RankExcl ℂ Recs.r917) (E1 : RankExcl ℂ Recs.r918) :
    IsEmpty (OnePoleData 22 6) :=
  onePole_wired (A := 21) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_22_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(23,3)`: 5 links. -/
theorem isEmpty_onePoleData_23_3
    (E0 : RankExcl ℂ Recs.r1056) (E1 : RankExcl ℂ Recs.r1057) (E2 : RankExcl ℂ Recs.r1058)
    (E3 : RankExcl ℂ Recs.r1059) (E4 : RankExcl ℂ Recs.r1060) :
    IsEmpty (OnePoleData 23 3) :=
  onePole_wired (A := 22) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_23_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(23,4)`: 3 links. -/
theorem isEmpty_onePoleData_23_4
    (E0 : RankExcl ℂ Recs.r62) (E1 : RankExcl ℂ Recs.r63) (E2 : RankExcl ℂ Recs.r64) :
    IsEmpty (OnePoleData 23 4) :=
  onePole_wired (A := 22) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_23_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(23,5)`: 3 links. -/
theorem isEmpty_onePoleData_23_5
    (E0 : RankExcl ℂ Recs.r795) (E1 : RankExcl ℂ Recs.r796) (E2 : RankExcl ℂ Recs.r797) :
    IsEmpty (OnePoleData 23 5) :=
  onePole_wired (A := 22) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_23_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(23,6)`: 2 links. -/
theorem isEmpty_onePoleData_23_6
    (E0 : RankExcl ℂ Recs.r919) (E1 : RankExcl ℂ Recs.r920) :
    IsEmpty (OnePoleData 23 6) :=
  onePole_wired (A := 22) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_23_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(24,3)`: 6 links. -/
theorem isEmpty_onePoleData_24_3
    (E0 : RankExcl ℂ Recs.r1061) (E1 : RankExcl ℂ Recs.r1062) (E2 : RankExcl ℂ Recs.r1063)
    (E3 : RankExcl ℂ Recs.r1064) (E4 : RankExcl ℂ Recs.r1065) (E5 : RankExcl ℂ Recs.r1066) :
    IsEmpty (OnePoleData 24 3) :=
  onePole_wired (A := 23) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_24_3 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(24,4)`: 3 links. -/
theorem isEmpty_onePoleData_24_4
    (E0 : RankExcl ℂ Recs.r65) (E1 : RankExcl ℂ Recs.r66) (E2 : RankExcl ℂ Recs.r67) :
    IsEmpty (OnePoleData 24 4) :=
  onePole_wired (A := 23) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_24_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(24,5)`: 3 links. -/
theorem isEmpty_onePoleData_24_5
    (E0 : RankExcl ℂ Recs.r798) (E1 : RankExcl ℂ Recs.r799) (E2 : RankExcl ℂ Recs.r800) :
    IsEmpty (OnePoleData 24 5) :=
  onePole_wired (A := 23) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_24_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(24,6)`: 2 links. -/
theorem isEmpty_onePoleData_24_6
    (E0 : RankExcl ℂ Recs.r921) (E1 : RankExcl ℂ Recs.r922) :
    IsEmpty (OnePoleData 24 6) :=
  onePole_wired (A := 23) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_24_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(25,3)`: 6 links. -/
theorem isEmpty_onePoleData_25_3
    (E0 : RankExcl ℂ Recs.r1067) (E1 : RankExcl ℂ Recs.r1068) (E2 : RankExcl ℂ Recs.r1069)
    (E3 : RankExcl ℂ Recs.r1070) (E4 : RankExcl ℂ Recs.r1071) (E5 : RankExcl ℂ Recs.r1072) :
    IsEmpty (OnePoleData 25 3) :=
  onePole_wired (A := 24) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_25_3 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(25,4)`: 3 links. -/
theorem isEmpty_onePoleData_25_4
    (E0 : RankExcl ℂ Recs.r68) (E1 : RankExcl ℂ Recs.r69) (E2 : RankExcl ℂ Recs.r70) :
    IsEmpty (OnePoleData 25 4) :=
  onePole_wired (A := 24) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_25_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(25,5)`: 3 links. -/
theorem isEmpty_onePoleData_25_5
    (E0 : RankExcl ℂ Recs.r801) (E1 : RankExcl ℂ Recs.r802) (E2 : RankExcl ℂ Recs.r803) :
    IsEmpty (OnePoleData 25 5) :=
  onePole_wired (A := 24) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_25_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(25,6)`: 2 links. -/
theorem isEmpty_onePoleData_25_6
    (E0 : RankExcl ℂ Recs.r923) (E1 : RankExcl ℂ Recs.r924) :
    IsEmpty (OnePoleData 25 6) :=
  onePole_wired (A := 24) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_25_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(26,3)`: 7 links. -/
theorem isEmpty_onePoleData_26_3
    (E0 : RankExcl ℂ Recs.r1073) (E1 : RankExcl ℂ Recs.r1074) (E2 : RankExcl ℂ Recs.r1075)
    (E3 : RankExcl ℂ Recs.r1076) (E4 : RankExcl ℂ Recs.r1077) (E5 : RankExcl ℂ Recs.r1078)
    (E6 : RankExcl ℂ Recs.r1079) :
    IsEmpty (OnePoleData 26 3) :=
  onePole_wired (A := 25) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_26_3 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(26,4)`: 4 links. -/
theorem isEmpty_onePoleData_26_4
    (E0 : RankExcl ℂ Recs.r71) (E1 : RankExcl ℂ Recs.r72) (E2 : RankExcl ℂ Recs.r73)
    (E3 : RankExcl ℂ Recs.r74) :
    IsEmpty (OnePoleData 26 4) :=
  onePole_wired (A := 25) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_26_4 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(26,5)`: 3 links. -/
theorem isEmpty_onePoleData_26_5
    (E0 : RankExcl ℂ Recs.r804) (E1 : RankExcl ℂ Recs.r805) (E2 : RankExcl ℂ Recs.r806) :
    IsEmpty (OnePoleData 26 5) :=
  onePole_wired (A := 25) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_26_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(26,6)`: 2 links. -/
theorem isEmpty_onePoleData_26_6
    (E0 : RankExcl ℂ Recs.r925) (E1 : RankExcl ℂ Recs.r926) :
    IsEmpty (OnePoleData 26 6) :=
  onePole_wired (A := 25) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_26_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(27,3)`: 7 links. -/
theorem isEmpty_onePoleData_27_3
    (E0 : RankExcl ℂ Recs.r1080) (E1 : RankExcl ℂ Recs.r1081) (E2 : RankExcl ℂ Recs.r1082)
    (E3 : RankExcl ℂ Recs.r1083) (E4 : RankExcl ℂ Recs.r1084) (E5 : RankExcl ℂ Recs.r1085)
    (E6 : RankExcl ℂ Recs.r1086) :
    IsEmpty (OnePoleData 27 3) :=
  onePole_wired (A := 26) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_27_3 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(27,4)`: 3 links. -/
theorem isEmpty_onePoleData_27_4
    (E0 : RankExcl ℂ Recs.r75) (E1 : RankExcl ℂ Recs.r76) (E2 : RankExcl ℂ Recs.r77) :
    IsEmpty (OnePoleData 27 4) :=
  onePole_wired (A := 26) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_27_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(27,5)`: 3 links. -/
theorem isEmpty_onePoleData_27_5
    (E0 : RankExcl ℂ Recs.r807) (E1 : RankExcl ℂ Recs.r808) (E2 : RankExcl ℂ Recs.r809) :
    IsEmpty (OnePoleData 27 5) :=
  onePole_wired (A := 26) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_27_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(27,6)`: 2 links. -/
theorem isEmpty_onePoleData_27_6
    (E0 : RankExcl ℂ Recs.r927) (E1 : RankExcl ℂ Recs.r928) :
    IsEmpty (OnePoleData 27 6) :=
  onePole_wired (A := 26) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_27_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(28,3)`: 5 links. -/
theorem isEmpty_onePoleData_28_3
    (E0 : RankExcl ℂ Recs.r1087) (E1 : RankExcl ℂ Recs.r1088) (E2 : RankExcl ℂ Recs.r1089)
    (E3 : RankExcl ℂ Recs.r1090) (E4 : RankExcl ℂ Recs.r1091) :
    IsEmpty (OnePoleData 28 3) :=
  onePole_wired (A := 27) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_28_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(28,4)`: 3 links. -/
theorem isEmpty_onePoleData_28_4
    (E0 : RankExcl ℂ Recs.r78) (E1 : RankExcl ℂ Recs.r79) (E2 : RankExcl ℂ Recs.r80) :
    IsEmpty (OnePoleData 28 4) :=
  onePole_wired (A := 27) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_28_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(28,5)`: 2 links. -/
theorem isEmpty_onePoleData_28_5
    (E0 : RankExcl ℂ Recs.r810) (E1 : RankExcl ℂ Recs.r811) :
    IsEmpty (OnePoleData 28 5) :=
  onePole_wired (A := 27) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_28_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(28,6)`: 3 links. -/
theorem isEmpty_onePoleData_28_6
    (E0 : RankExcl ℂ Recs.r929) (E1 : RankExcl ℂ Recs.r930) (E2 : RankExcl ℂ Recs.r931) :
    IsEmpty (OnePoleData 28 6) :=
  onePole_wired (A := 27) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_28_6 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(29,3)`: 5 links. -/
theorem isEmpty_onePoleData_29_3
    (E0 : RankExcl ℂ Recs.r1092) (E1 : RankExcl ℂ Recs.r1093) (E2 : RankExcl ℂ Recs.r1094)
    (E3 : RankExcl ℂ Recs.r1095) (E4 : RankExcl ℂ Recs.r1096) :
    IsEmpty (OnePoleData 29 3) :=
  onePole_wired (A := 28) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_29_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(29,4)`: 4 links. -/
theorem isEmpty_onePoleData_29_4
    (E0 : RankExcl ℂ Recs.r81) (E1 : RankExcl ℂ Recs.r82) (E2 : RankExcl ℂ Recs.r83)
    (E3 : RankExcl ℂ Recs.r84) :
    IsEmpty (OnePoleData 29 4) :=
  onePole_wired (A := 28) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_29_4 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(29,5)`: 3 links. -/
theorem isEmpty_onePoleData_29_5
    (E0 : RankExcl ℂ Recs.r812) (E1 : RankExcl ℂ Recs.r813) (E2 : RankExcl ℂ Recs.r814) :
    IsEmpty (OnePoleData 29 5) :=
  onePole_wired (A := 28) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_29_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(29,6)`: 2 links. -/
theorem isEmpty_onePoleData_29_6
    (E0 : RankExcl ℂ Recs.r932) (E1 : RankExcl ℂ Recs.r933) :
    IsEmpty (OnePoleData 29 6) :=
  onePole_wired (A := 28) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_29_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(30,3)`: 5 links. -/
theorem isEmpty_onePoleData_30_3
    (E0 : RankExcl ℂ Recs.r1097) (E1 : RankExcl ℂ Recs.r1098) (E2 : RankExcl ℂ Recs.r1099)
    (E3 : RankExcl ℂ Recs.r1100) (E4 : RankExcl ℂ Recs.r1101) :
    IsEmpty (OnePoleData 30 3) :=
  onePole_wired (A := 29) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_30_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(30,4)`: 3 links. -/
theorem isEmpty_onePoleData_30_4
    (E0 : RankExcl ℂ Recs.r85) (E1 : RankExcl ℂ Recs.r86) (E2 : RankExcl ℂ Recs.r87) :
    IsEmpty (OnePoleData 30 4) :=
  onePole_wired (A := 29) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_30_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(30,5)`: 3 links. -/
theorem isEmpty_onePoleData_30_5
    (E0 : RankExcl ℂ Recs.r815) (E1 : RankExcl ℂ Recs.r816) (E2 : RankExcl ℂ Recs.r817) :
    IsEmpty (OnePoleData 30 5) :=
  onePole_wired (A := 29) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_30_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(30,6)`: 2 links. -/
theorem isEmpty_onePoleData_30_6
    (E0 : RankExcl ℂ Recs.r934) (E1 : RankExcl ℂ Recs.r935) :
    IsEmpty (OnePoleData 30 6) :=
  onePole_wired (A := 29) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_30_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(31,3)`: 5 links. -/
theorem isEmpty_onePoleData_31_3
    (E0 : RankExcl ℂ Recs.r1102) (E1 : RankExcl ℂ Recs.r1103) (E2 : RankExcl ℂ Recs.r1104)
    (E3 : RankExcl ℂ Recs.r1105) (E4 : RankExcl ℂ Recs.r1106) :
    IsEmpty (OnePoleData 31 3) :=
  onePole_wired (A := 30) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_31_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(31,4)`: 3 links. -/
theorem isEmpty_onePoleData_31_4
    (E0 : RankExcl ℂ Recs.r88) (E1 : RankExcl ℂ Recs.r89) (E2 : RankExcl ℂ Recs.r90) :
    IsEmpty (OnePoleData 31 4) :=
  onePole_wired (A := 30) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_31_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(31,5)`: 2 links. -/
theorem isEmpty_onePoleData_31_5
    (E0 : RankExcl ℂ Recs.r818) (E1 : RankExcl ℂ Recs.r819) :
    IsEmpty (OnePoleData 31 5) :=
  onePole_wired (A := 30) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_31_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(31,6)`: 2 links. -/
theorem isEmpty_onePoleData_31_6
    (E0 : RankExcl ℂ Recs.r936) (E1 : RankExcl ℂ Recs.r937) :
    IsEmpty (OnePoleData 31 6) :=
  onePole_wired (A := 30) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_31_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(32,3)`: 4 links. -/
theorem isEmpty_onePoleData_32_3
    (E0 : RankExcl ℂ Recs.r1107) (E1 : RankExcl ℂ Recs.r1108) (E2 : RankExcl ℂ Recs.r1109)
    (E3 : RankExcl ℂ Recs.r1110) :
    IsEmpty (OnePoleData 32 3) :=
  onePole_wired (A := 31) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_32_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(32,4)`: 4 links. -/
theorem isEmpty_onePoleData_32_4
    (E0 : RankExcl ℂ Recs.r91) (E1 : RankExcl ℂ Recs.r92) (E2 : RankExcl ℂ Recs.r93)
    (E3 : RankExcl ℂ Recs.r94) :
    IsEmpty (OnePoleData 32 4) :=
  onePole_wired (A := 31) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_32_4 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(32,5)`: 2 links. -/
theorem isEmpty_onePoleData_32_5
    (E0 : RankExcl ℂ Recs.r820) (E1 : RankExcl ℂ Recs.r821) :
    IsEmpty (OnePoleData 32 5) :=
  onePole_wired (A := 31) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_32_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(32,6)`: 2 links. -/
theorem isEmpty_onePoleData_32_6
    (E0 : RankExcl ℂ Recs.r938) (E1 : RankExcl ℂ Recs.r939) :
    IsEmpty (OnePoleData 32 6) :=
  onePole_wired (A := 31) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_32_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(33,3)`: 5 links. -/
theorem isEmpty_onePoleData_33_3
    (E0 : RankExcl ℂ Recs.r1111) (E1 : RankExcl ℂ Recs.r1112) (E2 : RankExcl ℂ Recs.r1113)
    (E3 : RankExcl ℂ Recs.r1114) (E4 : RankExcl ℂ Recs.r1115) :
    IsEmpty (OnePoleData 33 3) :=
  onePole_wired (A := 32) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_33_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(33,4)`: 3 links. -/
theorem isEmpty_onePoleData_33_4
    (E0 : RankExcl ℂ Recs.r95) (E1 : RankExcl ℂ Recs.r96) (E2 : RankExcl ℂ Recs.r97) :
    IsEmpty (OnePoleData 33 4) :=
  onePole_wired (A := 32) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_33_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(33,5)`: 2 links. -/
theorem isEmpty_onePoleData_33_5
    (E0 : RankExcl ℂ Recs.r822) (E1 : RankExcl ℂ Recs.r823) :
    IsEmpty (OnePoleData 33 5) :=
  onePole_wired (A := 32) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_33_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(34,3)`: 5 links. -/
theorem isEmpty_onePoleData_34_3
    (E0 : RankExcl ℂ Recs.r1116) (E1 : RankExcl ℂ Recs.r1117) (E2 : RankExcl ℂ Recs.r1118)
    (E3 : RankExcl ℂ Recs.r1119) (E4 : RankExcl ℂ Recs.r1120) :
    IsEmpty (OnePoleData 34 3) :=
  onePole_wired (A := 33) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_34_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(34,4)`: 3 links. -/
theorem isEmpty_onePoleData_34_4
    (E0 : RankExcl ℂ Recs.r98) (E1 : RankExcl ℂ Recs.r99) (E2 : RankExcl ℂ Recs.r100) :
    IsEmpty (OnePoleData 34 4) :=
  onePole_wired (A := 33) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_34_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(34,5)`: 3 links. -/
theorem isEmpty_onePoleData_34_5
    (E0 : RankExcl ℂ Recs.r824) (E1 : RankExcl ℂ Recs.r825) (E2 : RankExcl ℂ Recs.r826) :
    IsEmpty (OnePoleData 34 5) :=
  onePole_wired (A := 33) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_34_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(34,6)`: 2 links. -/
theorem isEmpty_onePoleData_34_6
    (E0 : RankExcl ℂ Recs.r940) (E1 : RankExcl ℂ Recs.r941) :
    IsEmpty (OnePoleData 34 6) :=
  onePole_wired (A := 33) (B := 5) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_34_6 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(35,3)`: 5 links. -/
theorem isEmpty_onePoleData_35_3
    (E0 : RankExcl ℂ Recs.r1121) (E1 : RankExcl ℂ Recs.r1122) (E2 : RankExcl ℂ Recs.r1123)
    (E3 : RankExcl ℂ Recs.r1124) (E4 : RankExcl ℂ Recs.r1125) :
    IsEmpty (OnePoleData 35 3) :=
  onePole_wired (A := 34) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_35_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(35,4)`: 5 links. -/
theorem isEmpty_onePoleData_35_4
    (E0 : RankExcl ℂ Recs.r101) (E1 : RankExcl ℂ Recs.r102) (E2 : RankExcl ℂ Recs.r103)
    (E3 : RankExcl ℂ Recs.r104) (E4 : RankExcl ℂ Recs.r105) :
    IsEmpty (OnePoleData 35 4) :=
  onePole_wired (A := 34) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_35_4 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(35,5)`: 3 links. -/
theorem isEmpty_onePoleData_35_5
    (E0 : RankExcl ℂ Recs.r827) (E1 : RankExcl ℂ Recs.r828) (E2 : RankExcl ℂ Recs.r829) :
    IsEmpty (OnePoleData 35 5) :=
  onePole_wired (A := 34) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_35_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(36,3)`: 5 links. -/
theorem isEmpty_onePoleData_36_3
    (E0 : RankExcl ℂ Recs.r1126) (E1 : RankExcl ℂ Recs.r1127) (E2 : RankExcl ℂ Recs.r1128)
    (E3 : RankExcl ℂ Recs.r1129) (E4 : RankExcl ℂ Recs.r1130) :
    IsEmpty (OnePoleData 36 3) :=
  onePole_wired (A := 35) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_36_3 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(36,4)`: 3 links. -/
theorem isEmpty_onePoleData_36_4
    (E0 : RankExcl ℂ Recs.r106) (E1 : RankExcl ℂ Recs.r107) (E2 : RankExcl ℂ Recs.r108) :
    IsEmpty (OnePoleData 36 4) :=
  onePole_wired (A := 35) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_36_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(36,5)`: 2 links. -/
theorem isEmpty_onePoleData_36_5
    (E0 : RankExcl ℂ Recs.r830) (E1 : RankExcl ℂ Recs.r831) :
    IsEmpty (OnePoleData 36 5) :=
  onePole_wired (A := 35) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_36_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(37,3)`: 4 links. -/
theorem isEmpty_onePoleData_37_3
    (E0 : RankExcl ℂ Recs.r1131) (E1 : RankExcl ℂ Recs.r1132) (E2 : RankExcl ℂ Recs.r1133)
    (E3 : RankExcl ℂ Recs.r1134) :
    IsEmpty (OnePoleData 37 3) :=
  onePole_wired (A := 36) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_37_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(37,4)`: 2 links. -/
theorem isEmpty_onePoleData_37_4
    (E0 : RankExcl ℂ Recs.r109) (E1 : RankExcl ℂ Recs.r110) :
    IsEmpty (OnePoleData 37 4) :=
  onePole_wired (A := 36) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_37_4 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(37,5)`: 2 links. -/
theorem isEmpty_onePoleData_37_5
    (E0 : RankExcl ℂ Recs.r832) (E1 : RankExcl ℂ Recs.r833) :
    IsEmpty (OnePoleData 37 5) :=
  onePole_wired (A := 36) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_37_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(38,3)`: 4 links. -/
theorem isEmpty_onePoleData_38_3
    (E0 : RankExcl ℂ Recs.r1135) (E1 : RankExcl ℂ Recs.r1136) (E2 : RankExcl ℂ Recs.r1137)
    (E3 : RankExcl ℂ Recs.r1138) :
    IsEmpty (OnePoleData 38 3) :=
  onePole_wired (A := 37) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_38_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(38,4)`: 5 links. -/
theorem isEmpty_onePoleData_38_4
    (E0 : RankExcl ℂ Recs.r111) (E1 : RankExcl ℂ Recs.r112) (E2 : RankExcl ℂ Recs.r113)
    (E3 : RankExcl ℂ Recs.r114) (E4 : RankExcl ℂ Recs.r115) :
    IsEmpty (OnePoleData 38 4) :=
  onePole_wired (A := 37) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_38_4 E0 E1 E2 E3 E4 hf hg hlone (by omega) (by omega))

/-- `(38,5)`: 2 links. -/
theorem isEmpty_onePoleData_38_5
    (E0 : RankExcl ℂ Recs.r834) (E1 : RankExcl ℂ Recs.r835) :
    IsEmpty (OnePoleData 38 5) :=
  onePole_wired (A := 37) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_38_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(39,3)`: 4 links. -/
theorem isEmpty_onePoleData_39_3
    (E0 : RankExcl ℂ Recs.r1139) (E1 : RankExcl ℂ Recs.r1140) (E2 : RankExcl ℂ Recs.r1141)
    (E3 : RankExcl ℂ Recs.r1142) :
    IsEmpty (OnePoleData 39 3) :=
  onePole_wired (A := 38) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_39_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(39,4)`: 4 links. -/
theorem isEmpty_onePoleData_39_4
    (E0 : RankExcl ℂ Recs.r116) (E1 : RankExcl ℂ Recs.r117) (E2 : RankExcl ℂ Recs.r118)
    (E3 : RankExcl ℂ Recs.r119) :
    IsEmpty (OnePoleData 39 4) :=
  onePole_wired (A := 38) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_39_4 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(39,5)`: 3 links. -/
theorem isEmpty_onePoleData_39_5
    (E0 : RankExcl ℂ Recs.r836) (E1 : RankExcl ℂ Recs.r837) (E2 : RankExcl ℂ Recs.r838) :
    IsEmpty (OnePoleData 39 5) :=
  onePole_wired (A := 38) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_39_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(40,3)`: 4 links. -/
theorem isEmpty_onePoleData_40_3
    (E0 : RankExcl ℂ Recs.r1143) (E1 : RankExcl ℂ Recs.r1144) (E2 : RankExcl ℂ Recs.r1145)
    (E3 : RankExcl ℂ Recs.r1146) :
    IsEmpty (OnePoleData 40 3) :=
  onePole_wired (A := 39) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_40_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(40,4)`: 3 links. -/
theorem isEmpty_onePoleData_40_4
    (E0 : RankExcl ℂ Recs.r120) (E1 : RankExcl ℂ Recs.r121) (E2 : RankExcl ℂ Recs.r122) :
    IsEmpty (OnePoleData 40 4) :=
  onePole_wired (A := 39) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_40_4 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(40,5)`: 3 links. -/
theorem isEmpty_onePoleData_40_5
    (E0 : RankExcl ℂ Recs.r839) (E1 : RankExcl ℂ Recs.r840) (E2 : RankExcl ℂ Recs.r841) :
    IsEmpty (OnePoleData 40 5) :=
  onePole_wired (A := 39) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_40_5 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(41,3)`: 4 links. -/
theorem isEmpty_onePoleData_41_3
    (E0 : RankExcl ℂ Recs.r1147) (E1 : RankExcl ℂ Recs.r1148) (E2 : RankExcl ℂ Recs.r1149)
    (E3 : RankExcl ℂ Recs.r1150) :
    IsEmpty (OnePoleData 41 3) :=
  onePole_wired (A := 40) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_41_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(41,4)`: 7 links. -/
theorem isEmpty_onePoleData_41_4
    (E0 : RankExcl ℂ Recs.r123) (E1 : RankExcl ℂ Recs.r124) (E2 : RankExcl ℂ Recs.r125)
    (E3 : RankExcl ℂ Recs.r126) (E4 : RankExcl ℂ Recs.r127) (E5 : RankExcl ℂ Recs.r128)
    (E6 : RankExcl ℂ Recs.r129) :
    IsEmpty (OnePoleData 41 4) :=
  onePole_wired (A := 40) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_41_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(41,5)`: 2 links. -/
theorem isEmpty_onePoleData_41_5
    (E0 : RankExcl ℂ Recs.r842) (E1 : RankExcl ℂ Recs.r843) :
    IsEmpty (OnePoleData 41 5) :=
  onePole_wired (A := 40) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_41_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(42,3)`: 4 links. -/
theorem isEmpty_onePoleData_42_3
    (E0 : RankExcl ℂ Recs.r1151) (E1 : RankExcl ℂ Recs.r1152) (E2 : RankExcl ℂ Recs.r1153)
    (E3 : RankExcl ℂ Recs.r1154) :
    IsEmpty (OnePoleData 42 3) :=
  onePole_wired (A := 41) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_42_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(42,4)`: 7 links. -/
theorem isEmpty_onePoleData_42_4
    (E0 : RankExcl ℂ Recs.r130) (E1 : RankExcl ℂ Recs.r131) (E2 : RankExcl ℂ Recs.r132)
    (E3 : RankExcl ℂ Recs.r133) (E4 : RankExcl ℂ Recs.r134) (E5 : RankExcl ℂ Recs.r135)
    (E6 : RankExcl ℂ Recs.r136) :
    IsEmpty (OnePoleData 42 4) :=
  onePole_wired (A := 41) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_42_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(42,5)`: 2 links. -/
theorem isEmpty_onePoleData_42_5
    (E0 : RankExcl ℂ Recs.r844) (E1 : RankExcl ℂ Recs.r845) :
    IsEmpty (OnePoleData 42 5) :=
  onePole_wired (A := 41) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_42_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(43,3)`: 4 links. -/
theorem isEmpty_onePoleData_43_3
    (E0 : RankExcl ℂ Recs.r1155) (E1 : RankExcl ℂ Recs.r1156) (E2 : RankExcl ℂ Recs.r1157)
    (E3 : RankExcl ℂ Recs.r1158) :
    IsEmpty (OnePoleData 43 3) :=
  onePole_wired (A := 42) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_43_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(43,4)`: 7 links. -/
theorem isEmpty_onePoleData_43_4
    (E0 : RankExcl ℂ Recs.r137) (E1 : RankExcl ℂ Recs.r138) (E2 : RankExcl ℂ Recs.r139)
    (E3 : RankExcl ℂ Recs.r140) (E4 : RankExcl ℂ Recs.r141) (E5 : RankExcl ℂ Recs.r142)
    (E6 : RankExcl ℂ Recs.r143) :
    IsEmpty (OnePoleData 43 4) :=
  onePole_wired (A := 42) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_43_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(43,5)`: 2 links. -/
theorem isEmpty_onePoleData_43_5
    (E0 : RankExcl ℂ Recs.r846) (E1 : RankExcl ℂ Recs.r847) :
    IsEmpty (OnePoleData 43 5) :=
  onePole_wired (A := 42) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_43_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(44,3)`: 3 links. -/
theorem isEmpty_onePoleData_44_3
    (E0 : RankExcl ℂ Recs.r1159) (E1 : RankExcl ℂ Recs.r1160) (E2 : RankExcl ℂ Recs.r1161) :
    IsEmpty (OnePoleData 44 3) :=
  onePole_wired (A := 43) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_44_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(44,4)`: 8 links. -/
theorem isEmpty_onePoleData_44_4
    (E0 : RankExcl ℂ Recs.r144) (E1 : RankExcl ℂ Recs.r145) (E2 : RankExcl ℂ Recs.r146)
    (E3 : RankExcl ℂ Recs.r147) (E4 : RankExcl ℂ Recs.r148) (E5 : RankExcl ℂ Recs.r149)
    (E6 : RankExcl ℂ Recs.r150) (E7 : RankExcl ℂ Recs.r151) :
    IsEmpty (OnePoleData 44 4) :=
  onePole_wired (A := 43) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_44_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(44,5)`: 2 links. -/
theorem isEmpty_onePoleData_44_5
    (E0 : RankExcl ℂ Recs.r848) (E1 : RankExcl ℂ Recs.r849) :
    IsEmpty (OnePoleData 44 5) :=
  onePole_wired (A := 43) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_44_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(45,3)`: 4 links. -/
theorem isEmpty_onePoleData_45_3
    (E0 : RankExcl ℂ Recs.r1162) (E1 : RankExcl ℂ Recs.r1163) (E2 : RankExcl ℂ Recs.r1164)
    (E3 : RankExcl ℂ Recs.r1165) :
    IsEmpty (OnePoleData 45 3) :=
  onePole_wired (A := 44) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_45_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(45,4)`: 6 links. -/
theorem isEmpty_onePoleData_45_4
    (E0 : RankExcl ℂ Recs.r152) (E1 : RankExcl ℂ Recs.r153) (E2 : RankExcl ℂ Recs.r154)
    (E3 : RankExcl ℂ Recs.r155) (E4 : RankExcl ℂ Recs.r156) (E5 : RankExcl ℂ Recs.r157) :
    IsEmpty (OnePoleData 45 4) :=
  onePole_wired (A := 44) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_45_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(45,5)`: 2 links. -/
theorem isEmpty_onePoleData_45_5
    (E0 : RankExcl ℂ Recs.r850) (E1 : RankExcl ℂ Recs.r851) :
    IsEmpty (OnePoleData 45 5) :=
  onePole_wired (A := 44) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_45_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(46,3)`: 4 links. -/
theorem isEmpty_onePoleData_46_3
    (E0 : RankExcl ℂ Recs.r1166) (E1 : RankExcl ℂ Recs.r1167) (E2 : RankExcl ℂ Recs.r1168)
    (E3 : RankExcl ℂ Recs.r1169) :
    IsEmpty (OnePoleData 46 3) :=
  onePole_wired (A := 45) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_46_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(46,4)`: 7 links. -/
theorem isEmpty_onePoleData_46_4
    (E0 : RankExcl ℂ Recs.r158) (E1 : RankExcl ℂ Recs.r159) (E2 : RankExcl ℂ Recs.r160)
    (E3 : RankExcl ℂ Recs.r161) (E4 : RankExcl ℂ Recs.r162) (E5 : RankExcl ℂ Recs.r163)
    (E6 : RankExcl ℂ Recs.r164) :
    IsEmpty (OnePoleData 46 4) :=
  onePole_wired (A := 45) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_46_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(46,5)`: 2 links. -/
theorem isEmpty_onePoleData_46_5
    (E0 : RankExcl ℂ Recs.r852) (E1 : RankExcl ℂ Recs.r853) :
    IsEmpty (OnePoleData 46 5) :=
  onePole_wired (A := 45) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_46_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(47,3)`: 4 links. -/
theorem isEmpty_onePoleData_47_3
    (E0 : RankExcl ℂ Recs.r1170) (E1 : RankExcl ℂ Recs.r1171) (E2 : RankExcl ℂ Recs.r1172)
    (E3 : RankExcl ℂ Recs.r1173) :
    IsEmpty (OnePoleData 47 3) :=
  onePole_wired (A := 46) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_47_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(47,4)`: 8 links. -/
theorem isEmpty_onePoleData_47_4
    (E0 : RankExcl ℂ Recs.r165) (E1 : RankExcl ℂ Recs.r166) (E2 : RankExcl ℂ Recs.r167)
    (E3 : RankExcl ℂ Recs.r168) (E4 : RankExcl ℂ Recs.r169) (E5 : RankExcl ℂ Recs.r170)
    (E6 : RankExcl ℂ Recs.r171) (E7 : RankExcl ℂ Recs.r172) :
    IsEmpty (OnePoleData 47 4) :=
  onePole_wired (A := 46) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_47_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(47,5)`: 2 links. -/
theorem isEmpty_onePoleData_47_5
    (E0 : RankExcl ℂ Recs.r854) (E1 : RankExcl ℂ Recs.r855) :
    IsEmpty (OnePoleData 47 5) :=
  onePole_wired (A := 46) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_47_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(48,3)`: 4 links. -/
theorem isEmpty_onePoleData_48_3
    (E0 : RankExcl ℂ Recs.r1174) (E1 : RankExcl ℂ Recs.r1175) (E2 : RankExcl ℂ Recs.r1176)
    (E3 : RankExcl ℂ Recs.r1177) :
    IsEmpty (OnePoleData 48 3) :=
  onePole_wired (A := 47) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_48_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(48,4)`: 7 links. -/
theorem isEmpty_onePoleData_48_4
    (E0 : RankExcl ℂ Recs.r173) (E1 : RankExcl ℂ Recs.r174) (E2 : RankExcl ℂ Recs.r175)
    (E3 : RankExcl ℂ Recs.r176) (E4 : RankExcl ℂ Recs.r177) (E5 : RankExcl ℂ Recs.r178)
    (E6 : RankExcl ℂ Recs.r179) :
    IsEmpty (OnePoleData 48 4) :=
  onePole_wired (A := 47) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_48_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(48,5)`: 2 links. -/
theorem isEmpty_onePoleData_48_5
    (E0 : RankExcl ℂ Recs.r856) (E1 : RankExcl ℂ Recs.r857) :
    IsEmpty (OnePoleData 48 5) :=
  onePole_wired (A := 47) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_48_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(49,3)`: 4 links. -/
theorem isEmpty_onePoleData_49_3
    (E0 : RankExcl ℂ Recs.r1178) (E1 : RankExcl ℂ Recs.r1179) (E2 : RankExcl ℂ Recs.r1180)
    (E3 : RankExcl ℂ Recs.r1181) :
    IsEmpty (OnePoleData 49 3) :=
  onePole_wired (A := 48) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_49_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(49,4)`: 6 links. -/
theorem isEmpty_onePoleData_49_4
    (E0 : RankExcl ℂ Recs.r180) (E1 : RankExcl ℂ Recs.r181) (E2 : RankExcl ℂ Recs.r182)
    (E3 : RankExcl ℂ Recs.r183) (E4 : RankExcl ℂ Recs.r184) (E5 : RankExcl ℂ Recs.r185) :
    IsEmpty (OnePoleData 49 4) :=
  onePole_wired (A := 48) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_49_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(49,5)`: 2 links. -/
theorem isEmpty_onePoleData_49_5
    (E0 : RankExcl ℂ Recs.r858) (E1 : RankExcl ℂ Recs.r859) :
    IsEmpty (OnePoleData 49 5) :=
  onePole_wired (A := 48) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_49_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(50,3)`: 3 links. -/
theorem isEmpty_onePoleData_50_3
    (E0 : RankExcl ℂ Recs.r1182) (E1 : RankExcl ℂ Recs.r1183) (E2 : RankExcl ℂ Recs.r1184) :
    IsEmpty (OnePoleData 50 3) :=
  onePole_wired (A := 49) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_50_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(50,4)`: 7 links. -/
theorem isEmpty_onePoleData_50_4
    (E0 : RankExcl ℂ Recs.r186) (E1 : RankExcl ℂ Recs.r187) (E2 : RankExcl ℂ Recs.r188)
    (E3 : RankExcl ℂ Recs.r189) (E4 : RankExcl ℂ Recs.r190) (E5 : RankExcl ℂ Recs.r191)
    (E6 : RankExcl ℂ Recs.r192) :
    IsEmpty (OnePoleData 50 4) :=
  onePole_wired (A := 49) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_50_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(50,5)`: 2 links. -/
theorem isEmpty_onePoleData_50_5
    (E0 : RankExcl ℂ Recs.r860) (E1 : RankExcl ℂ Recs.r861) :
    IsEmpty (OnePoleData 50 5) :=
  onePole_wired (A := 49) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_50_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(51,3)`: 4 links. -/
theorem isEmpty_onePoleData_51_3
    (E0 : RankExcl ℂ Recs.r1185) (E1 : RankExcl ℂ Recs.r1186) (E2 : RankExcl ℂ Recs.r1187)
    (E3 : RankExcl ℂ Recs.r1188) :
    IsEmpty (OnePoleData 51 3) :=
  onePole_wired (A := 50) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_51_3 E0 E1 E2 E3 hf hg hlone (by omega) (by omega))

/-- `(51,4)`: 6 links. -/
theorem isEmpty_onePoleData_51_4
    (E0 : RankExcl ℂ Recs.r193) (E1 : RankExcl ℂ Recs.r194) (E2 : RankExcl ℂ Recs.r195)
    (E3 : RankExcl ℂ Recs.r196) (E4 : RankExcl ℂ Recs.r197) (E5 : RankExcl ℂ Recs.r198) :
    IsEmpty (OnePoleData 51 4) :=
  onePole_wired (A := 50) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_51_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(51,5)`: 2 links. -/
theorem isEmpty_onePoleData_51_5
    (E0 : RankExcl ℂ Recs.r862) (E1 : RankExcl ℂ Recs.r863) :
    IsEmpty (OnePoleData 51 5) :=
  onePole_wired (A := 50) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_51_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(52,3)`: 3 links. -/
theorem isEmpty_onePoleData_52_3
    (E0 : RankExcl ℂ Recs.r1189) (E1 : RankExcl ℂ Recs.r1190) (E2 : RankExcl ℂ Recs.r1191) :
    IsEmpty (OnePoleData 52 3) :=
  onePole_wired (A := 51) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_52_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(52,4)`: 6 links. -/
theorem isEmpty_onePoleData_52_4
    (E0 : RankExcl ℂ Recs.r199) (E1 : RankExcl ℂ Recs.r200) (E2 : RankExcl ℂ Recs.r201)
    (E3 : RankExcl ℂ Recs.r202) (E4 : RankExcl ℂ Recs.r203) (E5 : RankExcl ℂ Recs.r204) :
    IsEmpty (OnePoleData 52 4) :=
  onePole_wired (A := 51) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_52_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(52,5)`: 2 links. -/
theorem isEmpty_onePoleData_52_5
    (E0 : RankExcl ℂ Recs.r864) (E1 : RankExcl ℂ Recs.r865) :
    IsEmpty (OnePoleData 52 5) :=
  onePole_wired (A := 51) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_52_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(53,3)`: 3 links. -/
theorem isEmpty_onePoleData_53_3
    (E0 : RankExcl ℂ Recs.r1192) (E1 : RankExcl ℂ Recs.r1193) (E2 : RankExcl ℂ Recs.r1194) :
    IsEmpty (OnePoleData 53 3) :=
  onePole_wired (A := 52) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_53_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(53,4)`: 8 links. -/
theorem isEmpty_onePoleData_53_4
    (E0 : RankExcl ℂ Recs.r205) (E1 : RankExcl ℂ Recs.r206) (E2 : RankExcl ℂ Recs.r207)
    (E3 : RankExcl ℂ Recs.r208) (E4 : RankExcl ℂ Recs.r209) (E5 : RankExcl ℂ Recs.r210)
    (E6 : RankExcl ℂ Recs.r211) (E7 : RankExcl ℂ Recs.r212) :
    IsEmpty (OnePoleData 53 4) :=
  onePole_wired (A := 52) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_53_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(53,5)`: 2 links. -/
theorem isEmpty_onePoleData_53_5
    (E0 : RankExcl ℂ Recs.r866) (E1 : RankExcl ℂ Recs.r867) :
    IsEmpty (OnePoleData 53 5) :=
  onePole_wired (A := 52) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_53_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(54,3)`: 3 links. -/
theorem isEmpty_onePoleData_54_3
    (E0 : RankExcl ℂ Recs.r1195) (E1 : RankExcl ℂ Recs.r1196) (E2 : RankExcl ℂ Recs.r1197) :
    IsEmpty (OnePoleData 54 3) :=
  onePole_wired (A := 53) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_54_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(54,4)`: 6 links. -/
theorem isEmpty_onePoleData_54_4
    (E0 : RankExcl ℂ Recs.r213) (E1 : RankExcl ℂ Recs.r214) (E2 : RankExcl ℂ Recs.r215)
    (E3 : RankExcl ℂ Recs.r216) (E4 : RankExcl ℂ Recs.r217) (E5 : RankExcl ℂ Recs.r218) :
    IsEmpty (OnePoleData 54 4) :=
  onePole_wired (A := 53) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_54_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(54,5)`: 2 links. -/
theorem isEmpty_onePoleData_54_5
    (E0 : RankExcl ℂ Recs.r868) (E1 : RankExcl ℂ Recs.r869) :
    IsEmpty (OnePoleData 54 5) :=
  onePole_wired (A := 53) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_54_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(55,3)`: 3 links. -/
theorem isEmpty_onePoleData_55_3
    (E0 : RankExcl ℂ Recs.r1198) (E1 : RankExcl ℂ Recs.r1199) (E2 : RankExcl ℂ Recs.r1200) :
    IsEmpty (OnePoleData 55 3) :=
  onePole_wired (A := 54) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_55_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(55,4)`: 7 links. -/
theorem isEmpty_onePoleData_55_4
    (E0 : RankExcl ℂ Recs.r219) (E1 : RankExcl ℂ Recs.r220) (E2 : RankExcl ℂ Recs.r221)
    (E3 : RankExcl ℂ Recs.r222) (E4 : RankExcl ℂ Recs.r223) (E5 : RankExcl ℂ Recs.r224)
    (E6 : RankExcl ℂ Recs.r225) :
    IsEmpty (OnePoleData 55 4) :=
  onePole_wired (A := 54) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_55_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(55,5)`: 2 links. -/
theorem isEmpty_onePoleData_55_5
    (E0 : RankExcl ℂ Recs.r870) (E1 : RankExcl ℂ Recs.r871) :
    IsEmpty (OnePoleData 55 5) :=
  onePole_wired (A := 54) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_55_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(56,3)`: 3 links. -/
theorem isEmpty_onePoleData_56_3
    (E0 : RankExcl ℂ Recs.r1201) (E1 : RankExcl ℂ Recs.r1202) (E2 : RankExcl ℂ Recs.r1203) :
    IsEmpty (OnePoleData 56 3) :=
  onePole_wired (A := 55) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_56_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(56,4)`: 8 links. -/
theorem isEmpty_onePoleData_56_4
    (E0 : RankExcl ℂ Recs.r226) (E1 : RankExcl ℂ Recs.r227) (E2 : RankExcl ℂ Recs.r228)
    (E3 : RankExcl ℂ Recs.r229) (E4 : RankExcl ℂ Recs.r230) (E5 : RankExcl ℂ Recs.r231)
    (E6 : RankExcl ℂ Recs.r232) (E7 : RankExcl ℂ Recs.r233) :
    IsEmpty (OnePoleData 56 4) :=
  onePole_wired (A := 55) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_56_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(56,5)`: 2 links. -/
theorem isEmpty_onePoleData_56_5
    (E0 : RankExcl ℂ Recs.r872) (E1 : RankExcl ℂ Recs.r873) :
    IsEmpty (OnePoleData 56 5) :=
  onePole_wired (A := 55) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_56_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(57,3)`: 3 links. -/
theorem isEmpty_onePoleData_57_3
    (E0 : RankExcl ℂ Recs.r1204) (E1 : RankExcl ℂ Recs.r1205) (E2 : RankExcl ℂ Recs.r1206) :
    IsEmpty (OnePoleData 57 3) :=
  onePole_wired (A := 56) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_57_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(57,4)`: 6 links. -/
theorem isEmpty_onePoleData_57_4
    (E0 : RankExcl ℂ Recs.r234) (E1 : RankExcl ℂ Recs.r235) (E2 : RankExcl ℂ Recs.r236)
    (E3 : RankExcl ℂ Recs.r237) (E4 : RankExcl ℂ Recs.r238) (E5 : RankExcl ℂ Recs.r239) :
    IsEmpty (OnePoleData 57 4) :=
  onePole_wired (A := 56) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_57_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(58,3)`: 3 links. -/
theorem isEmpty_onePoleData_58_3
    (E0 : RankExcl ℂ Recs.r1207) (E1 : RankExcl ℂ Recs.r1208) (E2 : RankExcl ℂ Recs.r1209) :
    IsEmpty (OnePoleData 58 3) :=
  onePole_wired (A := 57) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_58_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(58,4)`: 6 links. -/
theorem isEmpty_onePoleData_58_4
    (E0 : RankExcl ℂ Recs.r240) (E1 : RankExcl ℂ Recs.r241) (E2 : RankExcl ℂ Recs.r242)
    (E3 : RankExcl ℂ Recs.r243) (E4 : RankExcl ℂ Recs.r244) (E5 : RankExcl ℂ Recs.r245) :
    IsEmpty (OnePoleData 58 4) :=
  onePole_wired (A := 57) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_58_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(59,3)`: 3 links. -/
theorem isEmpty_onePoleData_59_3
    (E0 : RankExcl ℂ Recs.r1210) (E1 : RankExcl ℂ Recs.r1211) (E2 : RankExcl ℂ Recs.r1212) :
    IsEmpty (OnePoleData 59 3) :=
  onePole_wired (A := 58) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_59_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(59,4)`: 8 links. -/
theorem isEmpty_onePoleData_59_4
    (E0 : RankExcl ℂ Recs.r246) (E1 : RankExcl ℂ Recs.r247) (E2 : RankExcl ℂ Recs.r248)
    (E3 : RankExcl ℂ Recs.r249) (E4 : RankExcl ℂ Recs.r250) (E5 : RankExcl ℂ Recs.r251)
    (E6 : RankExcl ℂ Recs.r252) (E7 : RankExcl ℂ Recs.r253) :
    IsEmpty (OnePoleData 59 4) :=
  onePole_wired (A := 58) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_59_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(60,3)`: 3 links. -/
theorem isEmpty_onePoleData_60_3
    (E0 : RankExcl ℂ Recs.r1213) (E1 : RankExcl ℂ Recs.r1214) (E2 : RankExcl ℂ Recs.r1215) :
    IsEmpty (OnePoleData 60 3) :=
  onePole_wired (A := 59) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_60_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(60,4)`: 6 links. -/
theorem isEmpty_onePoleData_60_4
    (E0 : RankExcl ℂ Recs.r254) (E1 : RankExcl ℂ Recs.r255) (E2 : RankExcl ℂ Recs.r256)
    (E3 : RankExcl ℂ Recs.r257) (E4 : RankExcl ℂ Recs.r258) (E5 : RankExcl ℂ Recs.r259) :
    IsEmpty (OnePoleData 60 4) :=
  onePole_wired (A := 59) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_60_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(60,5)`: 2 links. -/
theorem isEmpty_onePoleData_60_5
    (E0 : RankExcl ℂ Recs.r874) (E1 : RankExcl ℂ Recs.r875) :
    IsEmpty (OnePoleData 60 5) :=
  onePole_wired (A := 59) (B := 4) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_60_5 E0 E1 hf hg hlone (by omega) (by omega))

/-- `(61,3)`: 3 links. -/
theorem isEmpty_onePoleData_61_3
    (E0 : RankExcl ℂ Recs.r1216) (E1 : RankExcl ℂ Recs.r1217) (E2 : RankExcl ℂ Recs.r1218) :
    IsEmpty (OnePoleData 61 3) :=
  onePole_wired (A := 60) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_61_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(61,4)`: 6 links. -/
theorem isEmpty_onePoleData_61_4
    (E0 : RankExcl ℂ Recs.r260) (E1 : RankExcl ℂ Recs.r261) (E2 : RankExcl ℂ Recs.r262)
    (E3 : RankExcl ℂ Recs.r263) (E4 : RankExcl ℂ Recs.r264) (E5 : RankExcl ℂ Recs.r265) :
    IsEmpty (OnePoleData 61 4) :=
  onePole_wired (A := 60) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_61_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(62,3)`: 3 links. -/
theorem isEmpty_onePoleData_62_3
    (E0 : RankExcl ℂ Recs.r1219) (E1 : RankExcl ℂ Recs.r1220) (E2 : RankExcl ℂ Recs.r1221) :
    IsEmpty (OnePoleData 62 3) :=
  onePole_wired (A := 61) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_62_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(62,4)`: 8 links. -/
theorem isEmpty_onePoleData_62_4
    (E0 : RankExcl ℂ Recs.r266) (E1 : RankExcl ℂ Recs.r267) (E2 : RankExcl ℂ Recs.r268)
    (E3 : RankExcl ℂ Recs.r269) (E4 : RankExcl ℂ Recs.r270) (E5 : RankExcl ℂ Recs.r271)
    (E6 : RankExcl ℂ Recs.r272) (E7 : RankExcl ℂ Recs.r273) :
    IsEmpty (OnePoleData 62 4) :=
  onePole_wired (A := 61) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_62_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(63,3)`: 3 links. -/
theorem isEmpty_onePoleData_63_3
    (E0 : RankExcl ℂ Recs.r1222) (E1 : RankExcl ℂ Recs.r1223) (E2 : RankExcl ℂ Recs.r1224) :
    IsEmpty (OnePoleData 63 3) :=
  onePole_wired (A := 62) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_63_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(63,4)`: 7 links. -/
theorem isEmpty_onePoleData_63_4
    (E0 : RankExcl ℂ Recs.r274) (E1 : RankExcl ℂ Recs.r275) (E2 : RankExcl ℂ Recs.r276)
    (E3 : RankExcl ℂ Recs.r277) (E4 : RankExcl ℂ Recs.r278) (E5 : RankExcl ℂ Recs.r279)
    (E6 : RankExcl ℂ Recs.r280) :
    IsEmpty (OnePoleData 63 4) :=
  onePole_wired (A := 62) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_63_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(64,3)`: 3 links. -/
theorem isEmpty_onePoleData_64_3
    (E0 : RankExcl ℂ Recs.r1225) (E1 : RankExcl ℂ Recs.r1226) (E2 : RankExcl ℂ Recs.r1227) :
    IsEmpty (OnePoleData 64 3) :=
  onePole_wired (A := 63) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_64_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(64,4)`: 6 links. -/
theorem isEmpty_onePoleData_64_4
    (E0 : RankExcl ℂ Recs.r281) (E1 : RankExcl ℂ Recs.r282) (E2 : RankExcl ℂ Recs.r283)
    (E3 : RankExcl ℂ Recs.r284) (E4 : RankExcl ℂ Recs.r285) (E5 : RankExcl ℂ Recs.r286) :
    IsEmpty (OnePoleData 64 4) :=
  onePole_wired (A := 63) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_64_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(65,3)`: 3 links. -/
theorem isEmpty_onePoleData_65_3
    (E0 : RankExcl ℂ Recs.r1228) (E1 : RankExcl ℂ Recs.r1229) (E2 : RankExcl ℂ Recs.r1230) :
    IsEmpty (OnePoleData 65 3) :=
  onePole_wired (A := 64) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_65_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(65,4)`: 8 links. -/
theorem isEmpty_onePoleData_65_4
    (E0 : RankExcl ℂ Recs.r287) (E1 : RankExcl ℂ Recs.r288) (E2 : RankExcl ℂ Recs.r289)
    (E3 : RankExcl ℂ Recs.r290) (E4 : RankExcl ℂ Recs.r291) (E5 : RankExcl ℂ Recs.r292)
    (E6 : RankExcl ℂ Recs.r293) (E7 : RankExcl ℂ Recs.r294) :
    IsEmpty (OnePoleData 65 4) :=
  onePole_wired (A := 64) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_65_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(66,3)`: 3 links. -/
theorem isEmpty_onePoleData_66_3
    (E0 : RankExcl ℂ Recs.r1231) (E1 : RankExcl ℂ Recs.r1232) (E2 : RankExcl ℂ Recs.r1233) :
    IsEmpty (OnePoleData 66 3) :=
  onePole_wired (A := 65) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_66_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(66,4)`: 7 links. -/
theorem isEmpty_onePoleData_66_4
    (E0 : RankExcl ℂ Recs.r295) (E1 : RankExcl ℂ Recs.r296) (E2 : RankExcl ℂ Recs.r297)
    (E3 : RankExcl ℂ Recs.r298) (E4 : RankExcl ℂ Recs.r299) (E5 : RankExcl ℂ Recs.r300)
    (E6 : RankExcl ℂ Recs.r301) :
    IsEmpty (OnePoleData 66 4) :=
  onePole_wired (A := 65) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_66_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(67,3)`: 3 links. -/
theorem isEmpty_onePoleData_67_3
    (E0 : RankExcl ℂ Recs.r1234) (E1 : RankExcl ℂ Recs.r1235) (E2 : RankExcl ℂ Recs.r1236) :
    IsEmpty (OnePoleData 67 3) :=
  onePole_wired (A := 66) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_67_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(67,4)`: 6 links. -/
theorem isEmpty_onePoleData_67_4
    (E0 : RankExcl ℂ Recs.r302) (E1 : RankExcl ℂ Recs.r303) (E2 : RankExcl ℂ Recs.r304)
    (E3 : RankExcl ℂ Recs.r305) (E4 : RankExcl ℂ Recs.r306) (E5 : RankExcl ℂ Recs.r307) :
    IsEmpty (OnePoleData 67 4) :=
  onePole_wired (A := 66) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_67_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(68,3)`: 3 links. -/
theorem isEmpty_onePoleData_68_3
    (E0 : RankExcl ℂ Recs.r1237) (E1 : RankExcl ℂ Recs.r1238) (E2 : RankExcl ℂ Recs.r1239) :
    IsEmpty (OnePoleData 68 3) :=
  onePole_wired (A := 67) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_68_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(68,4)`: 7 links. -/
theorem isEmpty_onePoleData_68_4
    (E0 : RankExcl ℂ Recs.r308) (E1 : RankExcl ℂ Recs.r309) (E2 : RankExcl ℂ Recs.r310)
    (E3 : RankExcl ℂ Recs.r311) (E4 : RankExcl ℂ Recs.r312) (E5 : RankExcl ℂ Recs.r313)
    (E6 : RankExcl ℂ Recs.r314) :
    IsEmpty (OnePoleData 68 4) :=
  onePole_wired (A := 67) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_68_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(69,3)`: 3 links. -/
theorem isEmpty_onePoleData_69_3
    (E0 : RankExcl ℂ Recs.r1240) (E1 : RankExcl ℂ Recs.r1241) (E2 : RankExcl ℂ Recs.r1242) :
    IsEmpty (OnePoleData 69 3) :=
  onePole_wired (A := 68) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_69_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(69,4)`: 7 links. -/
theorem isEmpty_onePoleData_69_4
    (E0 : RankExcl ℂ Recs.r315) (E1 : RankExcl ℂ Recs.r316) (E2 : RankExcl ℂ Recs.r317)
    (E3 : RankExcl ℂ Recs.r318) (E4 : RankExcl ℂ Recs.r319) (E5 : RankExcl ℂ Recs.r320)
    (E6 : RankExcl ℂ Recs.r321) :
    IsEmpty (OnePoleData 69 4) :=
  onePole_wired (A := 68) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_69_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(70,3)`: 3 links. -/
theorem isEmpty_onePoleData_70_3
    (E0 : RankExcl ℂ Recs.r1243) (E1 : RankExcl ℂ Recs.r1244) (E2 : RankExcl ℂ Recs.r1245) :
    IsEmpty (OnePoleData 70 3) :=
  onePole_wired (A := 69) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_70_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(70,4)`: 6 links. -/
theorem isEmpty_onePoleData_70_4
    (E0 : RankExcl ℂ Recs.r322) (E1 : RankExcl ℂ Recs.r323) (E2 : RankExcl ℂ Recs.r324)
    (E3 : RankExcl ℂ Recs.r325) (E4 : RankExcl ℂ Recs.r326) (E5 : RankExcl ℂ Recs.r327) :
    IsEmpty (OnePoleData 70 4) :=
  onePole_wired (A := 69) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_70_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(71,3)`: 3 links. -/
theorem isEmpty_onePoleData_71_3
    (E0 : RankExcl ℂ Recs.r1246) (E1 : RankExcl ℂ Recs.r1247) (E2 : RankExcl ℂ Recs.r1248) :
    IsEmpty (OnePoleData 71 3) :=
  onePole_wired (A := 70) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_71_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(71,4)`: 8 links. -/
theorem isEmpty_onePoleData_71_4
    (E0 : RankExcl ℂ Recs.r328) (E1 : RankExcl ℂ Recs.r329) (E2 : RankExcl ℂ Recs.r330)
    (E3 : RankExcl ℂ Recs.r331) (E4 : RankExcl ℂ Recs.r332) (E5 : RankExcl ℂ Recs.r333)
    (E6 : RankExcl ℂ Recs.r334) (E7 : RankExcl ℂ Recs.r335) :
    IsEmpty (OnePoleData 71 4) :=
  onePole_wired (A := 70) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_71_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(72,3)`: 3 links. -/
theorem isEmpty_onePoleData_72_3
    (E0 : RankExcl ℂ Recs.r1249) (E1 : RankExcl ℂ Recs.r1250) (E2 : RankExcl ℂ Recs.r1251) :
    IsEmpty (OnePoleData 72 3) :=
  onePole_wired (A := 71) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_72_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(72,4)`: 7 links. -/
theorem isEmpty_onePoleData_72_4
    (E0 : RankExcl ℂ Recs.r336) (E1 : RankExcl ℂ Recs.r337) (E2 : RankExcl ℂ Recs.r338)
    (E3 : RankExcl ℂ Recs.r339) (E4 : RankExcl ℂ Recs.r340) (E5 : RankExcl ℂ Recs.r341)
    (E6 : RankExcl ℂ Recs.r342) :
    IsEmpty (OnePoleData 72 4) :=
  onePole_wired (A := 71) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_72_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(73,3)`: 3 links. -/
theorem isEmpty_onePoleData_73_3
    (E0 : RankExcl ℂ Recs.r1252) (E1 : RankExcl ℂ Recs.r1253) (E2 : RankExcl ℂ Recs.r1254) :
    IsEmpty (OnePoleData 73 3) :=
  onePole_wired (A := 72) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_73_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(73,4)`: 7 links. -/
theorem isEmpty_onePoleData_73_4
    (E0 : RankExcl ℂ Recs.r343) (E1 : RankExcl ℂ Recs.r344) (E2 : RankExcl ℂ Recs.r345)
    (E3 : RankExcl ℂ Recs.r346) (E4 : RankExcl ℂ Recs.r347) (E5 : RankExcl ℂ Recs.r348)
    (E6 : RankExcl ℂ Recs.r349) :
    IsEmpty (OnePoleData 73 4) :=
  onePole_wired (A := 72) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_73_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(74,3)`: 3 links. -/
theorem isEmpty_onePoleData_74_3
    (E0 : RankExcl ℂ Recs.r1255) (E1 : RankExcl ℂ Recs.r1256) (E2 : RankExcl ℂ Recs.r1257) :
    IsEmpty (OnePoleData 74 3) :=
  onePole_wired (A := 73) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_74_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(74,4)`: 8 links. -/
theorem isEmpty_onePoleData_74_4
    (E0 : RankExcl ℂ Recs.r350) (E1 : RankExcl ℂ Recs.r351) (E2 : RankExcl ℂ Recs.r352)
    (E3 : RankExcl ℂ Recs.r353) (E4 : RankExcl ℂ Recs.r354) (E5 : RankExcl ℂ Recs.r355)
    (E6 : RankExcl ℂ Recs.r356) (E7 : RankExcl ℂ Recs.r357) :
    IsEmpty (OnePoleData 74 4) :=
  onePole_wired (A := 73) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_74_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(75,3)`: 3 links. -/
theorem isEmpty_onePoleData_75_3
    (E0 : RankExcl ℂ Recs.r1258) (E1 : RankExcl ℂ Recs.r1259) (E2 : RankExcl ℂ Recs.r1260) :
    IsEmpty (OnePoleData 75 3) :=
  onePole_wired (A := 74) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_75_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(75,4)`: 6 links. -/
theorem isEmpty_onePoleData_75_4
    (E0 : RankExcl ℂ Recs.r358) (E1 : RankExcl ℂ Recs.r359) (E2 : RankExcl ℂ Recs.r360)
    (E3 : RankExcl ℂ Recs.r361) (E4 : RankExcl ℂ Recs.r362) (E5 : RankExcl ℂ Recs.r363) :
    IsEmpty (OnePoleData 75 4) :=
  onePole_wired (A := 74) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_75_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(76,3)`: 3 links. -/
theorem isEmpty_onePoleData_76_3
    (E0 : RankExcl ℂ Recs.r1261) (E1 : RankExcl ℂ Recs.r1262) (E2 : RankExcl ℂ Recs.r1263) :
    IsEmpty (OnePoleData 76 3) :=
  onePole_wired (A := 75) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_76_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(76,4)`: 7 links. -/
theorem isEmpty_onePoleData_76_4
    (E0 : RankExcl ℂ Recs.r364) (E1 : RankExcl ℂ Recs.r365) (E2 : RankExcl ℂ Recs.r366)
    (E3 : RankExcl ℂ Recs.r367) (E4 : RankExcl ℂ Recs.r368) (E5 : RankExcl ℂ Recs.r369)
    (E6 : RankExcl ℂ Recs.r370) :
    IsEmpty (OnePoleData 76 4) :=
  onePole_wired (A := 75) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_76_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(77,3)`: 3 links. -/
theorem isEmpty_onePoleData_77_3
    (E0 : RankExcl ℂ Recs.r1264) (E1 : RankExcl ℂ Recs.r1265) (E2 : RankExcl ℂ Recs.r1266) :
    IsEmpty (OnePoleData 77 3) :=
  onePole_wired (A := 76) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_77_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(77,4)`: 8 links. -/
theorem isEmpty_onePoleData_77_4
    (E0 : RankExcl ℂ Recs.r371) (E1 : RankExcl ℂ Recs.r372) (E2 : RankExcl ℂ Recs.r373)
    (E3 : RankExcl ℂ Recs.r374) (E4 : RankExcl ℂ Recs.r375) (E5 : RankExcl ℂ Recs.r376)
    (E6 : RankExcl ℂ Recs.r377) (E7 : RankExcl ℂ Recs.r378) :
    IsEmpty (OnePoleData 77 4) :=
  onePole_wired (A := 76) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_77_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(78,3)`: 3 links. -/
theorem isEmpty_onePoleData_78_3
    (E0 : RankExcl ℂ Recs.r1267) (E1 : RankExcl ℂ Recs.r1268) (E2 : RankExcl ℂ Recs.r1269) :
    IsEmpty (OnePoleData 78 3) :=
  onePole_wired (A := 77) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_78_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(78,4)`: 6 links. -/
theorem isEmpty_onePoleData_78_4
    (E0 : RankExcl ℂ Recs.r379) (E1 : RankExcl ℂ Recs.r380) (E2 : RankExcl ℂ Recs.r381)
    (E3 : RankExcl ℂ Recs.r382) (E4 : RankExcl ℂ Recs.r383) (E5 : RankExcl ℂ Recs.r384) :
    IsEmpty (OnePoleData 78 4) :=
  onePole_wired (A := 77) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_78_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(79,3)`: 3 links. -/
theorem isEmpty_onePoleData_79_3
    (E0 : RankExcl ℂ Recs.r1270) (E1 : RankExcl ℂ Recs.r1271) (E2 : RankExcl ℂ Recs.r1272) :
    IsEmpty (OnePoleData 79 3) :=
  onePole_wired (A := 78) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_79_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(79,4)`: 7 links. -/
theorem isEmpty_onePoleData_79_4
    (E0 : RankExcl ℂ Recs.r385) (E1 : RankExcl ℂ Recs.r386) (E2 : RankExcl ℂ Recs.r387)
    (E3 : RankExcl ℂ Recs.r388) (E4 : RankExcl ℂ Recs.r389) (E5 : RankExcl ℂ Recs.r390)
    (E6 : RankExcl ℂ Recs.r391) :
    IsEmpty (OnePoleData 79 4) :=
  onePole_wired (A := 78) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_79_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(80,3)`: 3 links. -/
theorem isEmpty_onePoleData_80_3
    (E0 : RankExcl ℂ Recs.r1273) (E1 : RankExcl ℂ Recs.r1274) (E2 : RankExcl ℂ Recs.r1275) :
    IsEmpty (OnePoleData 80 3) :=
  onePole_wired (A := 79) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_80_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(80,4)`: 8 links. -/
theorem isEmpty_onePoleData_80_4
    (E0 : RankExcl ℂ Recs.r392) (E1 : RankExcl ℂ Recs.r393) (E2 : RankExcl ℂ Recs.r394)
    (E3 : RankExcl ℂ Recs.r395) (E4 : RankExcl ℂ Recs.r396) (E5 : RankExcl ℂ Recs.r397)
    (E6 : RankExcl ℂ Recs.r398) (E7 : RankExcl ℂ Recs.r399) :
    IsEmpty (OnePoleData 80 4) :=
  onePole_wired (A := 79) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_80_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(81,3)`: 3 links. -/
theorem isEmpty_onePoleData_81_3
    (E0 : RankExcl ℂ Recs.r1276) (E1 : RankExcl ℂ Recs.r1277) (E2 : RankExcl ℂ Recs.r1278) :
    IsEmpty (OnePoleData 81 3) :=
  onePole_wired (A := 80) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_81_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(81,4)`: 6 links. -/
theorem isEmpty_onePoleData_81_4
    (E0 : RankExcl ℂ Recs.r400) (E1 : RankExcl ℂ Recs.r401) (E2 : RankExcl ℂ Recs.r402)
    (E3 : RankExcl ℂ Recs.r403) (E4 : RankExcl ℂ Recs.r404) (E5 : RankExcl ℂ Recs.r405) :
    IsEmpty (OnePoleData 81 4) :=
  onePole_wired (A := 80) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_81_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(82,3)`: 3 links. -/
theorem isEmpty_onePoleData_82_3
    (E0 : RankExcl ℂ Recs.r1279) (E1 : RankExcl ℂ Recs.r1280) (E2 : RankExcl ℂ Recs.r1281) :
    IsEmpty (OnePoleData 82 3) :=
  onePole_wired (A := 81) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_82_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(82,4)`: 7 links. -/
theorem isEmpty_onePoleData_82_4
    (E0 : RankExcl ℂ Recs.r406) (E1 : RankExcl ℂ Recs.r407) (E2 : RankExcl ℂ Recs.r408)
    (E3 : RankExcl ℂ Recs.r409) (E4 : RankExcl ℂ Recs.r410) (E5 : RankExcl ℂ Recs.r411)
    (E6 : RankExcl ℂ Recs.r412) :
    IsEmpty (OnePoleData 82 4) :=
  onePole_wired (A := 81) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_82_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(83,3)`: 3 links. -/
theorem isEmpty_onePoleData_83_3
    (E0 : RankExcl ℂ Recs.r1282) (E1 : RankExcl ℂ Recs.r1283) (E2 : RankExcl ℂ Recs.r1284) :
    IsEmpty (OnePoleData 83 3) :=
  onePole_wired (A := 82) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_83_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(83,4)`: 8 links. -/
theorem isEmpty_onePoleData_83_4
    (E0 : RankExcl ℂ Recs.r413) (E1 : RankExcl ℂ Recs.r414) (E2 : RankExcl ℂ Recs.r415)
    (E3 : RankExcl ℂ Recs.r416) (E4 : RankExcl ℂ Recs.r417) (E5 : RankExcl ℂ Recs.r418)
    (E6 : RankExcl ℂ Recs.r419) (E7 : RankExcl ℂ Recs.r420) :
    IsEmpty (OnePoleData 83 4) :=
  onePole_wired (A := 82) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_83_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(84,3)`: 3 links. -/
theorem isEmpty_onePoleData_84_3
    (E0 : RankExcl ℂ Recs.r1285) (E1 : RankExcl ℂ Recs.r1286) (E2 : RankExcl ℂ Recs.r1287) :
    IsEmpty (OnePoleData 84 3) :=
  onePole_wired (A := 83) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_84_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(84,4)`: 6 links. -/
theorem isEmpty_onePoleData_84_4
    (E0 : RankExcl ℂ Recs.r421) (E1 : RankExcl ℂ Recs.r422) (E2 : RankExcl ℂ Recs.r423)
    (E3 : RankExcl ℂ Recs.r424) (E4 : RankExcl ℂ Recs.r425) (E5 : RankExcl ℂ Recs.r426) :
    IsEmpty (OnePoleData 84 4) :=
  onePole_wired (A := 83) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_84_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(85,3)`: 3 links. -/
theorem isEmpty_onePoleData_85_3
    (E0 : RankExcl ℂ Recs.r1288) (E1 : RankExcl ℂ Recs.r1289) (E2 : RankExcl ℂ Recs.r1290) :
    IsEmpty (OnePoleData 85 3) :=
  onePole_wired (A := 84) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_85_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(85,4)`: 6 links. -/
theorem isEmpty_onePoleData_85_4
    (E0 : RankExcl ℂ Recs.r427) (E1 : RankExcl ℂ Recs.r428) (E2 : RankExcl ℂ Recs.r429)
    (E3 : RankExcl ℂ Recs.r430) (E4 : RankExcl ℂ Recs.r431) (E5 : RankExcl ℂ Recs.r432) :
    IsEmpty (OnePoleData 85 4) :=
  onePole_wired (A := 84) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_85_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(86,3)`: 3 links. -/
theorem isEmpty_onePoleData_86_3
    (E0 : RankExcl ℂ Recs.r1291) (E1 : RankExcl ℂ Recs.r1292) (E2 : RankExcl ℂ Recs.r1293) :
    IsEmpty (OnePoleData 86 3) :=
  onePole_wired (A := 85) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_86_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(86,4)`: 8 links. -/
theorem isEmpty_onePoleData_86_4
    (E0 : RankExcl ℂ Recs.r433) (E1 : RankExcl ℂ Recs.r434) (E2 : RankExcl ℂ Recs.r435)
    (E3 : RankExcl ℂ Recs.r436) (E4 : RankExcl ℂ Recs.r437) (E5 : RankExcl ℂ Recs.r438)
    (E6 : RankExcl ℂ Recs.r439) (E7 : RankExcl ℂ Recs.r440) :
    IsEmpty (OnePoleData 86 4) :=
  onePole_wired (A := 85) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_86_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(87,3)`: 3 links. -/
theorem isEmpty_onePoleData_87_3
    (E0 : RankExcl ℂ Recs.r1294) (E1 : RankExcl ℂ Recs.r1295) (E2 : RankExcl ℂ Recs.r1296) :
    IsEmpty (OnePoleData 87 3) :=
  onePole_wired (A := 86) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_87_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(87,4)`: 7 links. -/
theorem isEmpty_onePoleData_87_4
    (E0 : RankExcl ℂ Recs.r441) (E1 : RankExcl ℂ Recs.r442) (E2 : RankExcl ℂ Recs.r443)
    (E3 : RankExcl ℂ Recs.r444) (E4 : RankExcl ℂ Recs.r445) (E5 : RankExcl ℂ Recs.r446)
    (E6 : RankExcl ℂ Recs.r447) :
    IsEmpty (OnePoleData 87 4) :=
  onePole_wired (A := 86) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_87_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(88,3)`: 3 links. -/
theorem isEmpty_onePoleData_88_3
    (E0 : RankExcl ℂ Recs.r1297) (E1 : RankExcl ℂ Recs.r1298) (E2 : RankExcl ℂ Recs.r1299) :
    IsEmpty (OnePoleData 88 3) :=
  onePole_wired (A := 87) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_88_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(88,4)`: 6 links. -/
theorem isEmpty_onePoleData_88_4
    (E0 : RankExcl ℂ Recs.r448) (E1 : RankExcl ℂ Recs.r449) (E2 : RankExcl ℂ Recs.r450)
    (E3 : RankExcl ℂ Recs.r451) (E4 : RankExcl ℂ Recs.r452) (E5 : RankExcl ℂ Recs.r453) :
    IsEmpty (OnePoleData 88 4) :=
  onePole_wired (A := 87) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_88_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(89,3)`: 3 links. -/
theorem isEmpty_onePoleData_89_3
    (E0 : RankExcl ℂ Recs.r1300) (E1 : RankExcl ℂ Recs.r1301) (E2 : RankExcl ℂ Recs.r1302) :
    IsEmpty (OnePoleData 89 3) :=
  onePole_wired (A := 88) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_89_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(89,4)`: 8 links. -/
theorem isEmpty_onePoleData_89_4
    (E0 : RankExcl ℂ Recs.r454) (E1 : RankExcl ℂ Recs.r455) (E2 : RankExcl ℂ Recs.r456)
    (E3 : RankExcl ℂ Recs.r457) (E4 : RankExcl ℂ Recs.r458) (E5 : RankExcl ℂ Recs.r459)
    (E6 : RankExcl ℂ Recs.r460) (E7 : RankExcl ℂ Recs.r461) :
    IsEmpty (OnePoleData 89 4) :=
  onePole_wired (A := 88) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_89_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(90,3)`: 3 links. -/
theorem isEmpty_onePoleData_90_3
    (E0 : RankExcl ℂ Recs.r1303) (E1 : RankExcl ℂ Recs.r1304) (E2 : RankExcl ℂ Recs.r1305) :
    IsEmpty (OnePoleData 90 3) :=
  onePole_wired (A := 89) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_90_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(90,4)`: 7 links. -/
theorem isEmpty_onePoleData_90_4
    (E0 : RankExcl ℂ Recs.r462) (E1 : RankExcl ℂ Recs.r463) (E2 : RankExcl ℂ Recs.r464)
    (E3 : RankExcl ℂ Recs.r465) (E4 : RankExcl ℂ Recs.r466) (E5 : RankExcl ℂ Recs.r467)
    (E6 : RankExcl ℂ Recs.r468) :
    IsEmpty (OnePoleData 90 4) :=
  onePole_wired (A := 89) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_90_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(91,3)`: 3 links. -/
theorem isEmpty_onePoleData_91_3
    (E0 : RankExcl ℂ Recs.r1306) (E1 : RankExcl ℂ Recs.r1307) (E2 : RankExcl ℂ Recs.r1308) :
    IsEmpty (OnePoleData 91 3) :=
  onePole_wired (A := 90) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_91_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(91,4)`: 6 links. -/
theorem isEmpty_onePoleData_91_4
    (E0 : RankExcl ℂ Recs.r469) (E1 : RankExcl ℂ Recs.r470) (E2 : RankExcl ℂ Recs.r471)
    (E3 : RankExcl ℂ Recs.r472) (E4 : RankExcl ℂ Recs.r473) (E5 : RankExcl ℂ Recs.r474) :
    IsEmpty (OnePoleData 91 4) :=
  onePole_wired (A := 90) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_91_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(92,3)`: 3 links. -/
theorem isEmpty_onePoleData_92_3
    (E0 : RankExcl ℂ Recs.r1309) (E1 : RankExcl ℂ Recs.r1310) (E2 : RankExcl ℂ Recs.r1311) :
    IsEmpty (OnePoleData 92 3) :=
  onePole_wired (A := 91) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_92_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(92,4)`: 8 links. -/
theorem isEmpty_onePoleData_92_4
    (E0 : RankExcl ℂ Recs.r475) (E1 : RankExcl ℂ Recs.r476) (E2 : RankExcl ℂ Recs.r477)
    (E3 : RankExcl ℂ Recs.r478) (E4 : RankExcl ℂ Recs.r479) (E5 : RankExcl ℂ Recs.r480)
    (E6 : RankExcl ℂ Recs.r481) (E7 : RankExcl ℂ Recs.r482) :
    IsEmpty (OnePoleData 92 4) :=
  onePole_wired (A := 91) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_92_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(93,3)`: 3 links. -/
theorem isEmpty_onePoleData_93_3
    (E0 : RankExcl ℂ Recs.r1312) (E1 : RankExcl ℂ Recs.r1313) (E2 : RankExcl ℂ Recs.r1314) :
    IsEmpty (OnePoleData 93 3) :=
  onePole_wired (A := 92) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_93_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(93,4)`: 7 links. -/
theorem isEmpty_onePoleData_93_4
    (E0 : RankExcl ℂ Recs.r483) (E1 : RankExcl ℂ Recs.r484) (E2 : RankExcl ℂ Recs.r485)
    (E3 : RankExcl ℂ Recs.r486) (E4 : RankExcl ℂ Recs.r487) (E5 : RankExcl ℂ Recs.r488)
    (E6 : RankExcl ℂ Recs.r489) :
    IsEmpty (OnePoleData 93 4) :=
  onePole_wired (A := 92) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_93_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(94,3)`: 3 links. -/
theorem isEmpty_onePoleData_94_3
    (E0 : RankExcl ℂ Recs.r1315) (E1 : RankExcl ℂ Recs.r1316) (E2 : RankExcl ℂ Recs.r1317) :
    IsEmpty (OnePoleData 94 3) :=
  onePole_wired (A := 93) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_94_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(94,4)`: 6 links. -/
theorem isEmpty_onePoleData_94_4
    (E0 : RankExcl ℂ Recs.r490) (E1 : RankExcl ℂ Recs.r491) (E2 : RankExcl ℂ Recs.r492)
    (E3 : RankExcl ℂ Recs.r493) (E4 : RankExcl ℂ Recs.r494) (E5 : RankExcl ℂ Recs.r495) :
    IsEmpty (OnePoleData 94 4) :=
  onePole_wired (A := 93) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_94_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(95,3)`: 3 links. -/
theorem isEmpty_onePoleData_95_3
    (E0 : RankExcl ℂ Recs.r1318) (E1 : RankExcl ℂ Recs.r1319) (E2 : RankExcl ℂ Recs.r1320) :
    IsEmpty (OnePoleData 95 3) :=
  onePole_wired (A := 94) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_95_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(95,4)`: 8 links. -/
theorem isEmpty_onePoleData_95_4
    (E0 : RankExcl ℂ Recs.r496) (E1 : RankExcl ℂ Recs.r497) (E2 : RankExcl ℂ Recs.r498)
    (E3 : RankExcl ℂ Recs.r499) (E4 : RankExcl ℂ Recs.r500) (E5 : RankExcl ℂ Recs.r501)
    (E6 : RankExcl ℂ Recs.r502) (E7 : RankExcl ℂ Recs.r503) :
    IsEmpty (OnePoleData 95 4) :=
  onePole_wired (A := 94) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_95_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(96,3)`: 3 links. -/
theorem isEmpty_onePoleData_96_3
    (E0 : RankExcl ℂ Recs.r1321) (E1 : RankExcl ℂ Recs.r1322) (E2 : RankExcl ℂ Recs.r1323) :
    IsEmpty (OnePoleData 96 3) :=
  onePole_wired (A := 95) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_96_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(96,4)`: 7 links. -/
theorem isEmpty_onePoleData_96_4
    (E0 : RankExcl ℂ Recs.r504) (E1 : RankExcl ℂ Recs.r505) (E2 : RankExcl ℂ Recs.r506)
    (E3 : RankExcl ℂ Recs.r507) (E4 : RankExcl ℂ Recs.r508) (E5 : RankExcl ℂ Recs.r509)
    (E6 : RankExcl ℂ Recs.r510) :
    IsEmpty (OnePoleData 96 4) :=
  onePole_wired (A := 95) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_96_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(97,3)`: 3 links. -/
theorem isEmpty_onePoleData_97_3
    (E0 : RankExcl ℂ Recs.r1324) (E1 : RankExcl ℂ Recs.r1325) (E2 : RankExcl ℂ Recs.r1326) :
    IsEmpty (OnePoleData 97 3) :=
  onePole_wired (A := 96) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_97_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(97,4)`: 6 links. -/
theorem isEmpty_onePoleData_97_4
    (E0 : RankExcl ℂ Recs.r511) (E1 : RankExcl ℂ Recs.r512) (E2 : RankExcl ℂ Recs.r513)
    (E3 : RankExcl ℂ Recs.r514) (E4 : RankExcl ℂ Recs.r515) (E5 : RankExcl ℂ Recs.r516) :
    IsEmpty (OnePoleData 97 4) :=
  onePole_wired (A := 96) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_97_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(98,3)`: 3 links. -/
theorem isEmpty_onePoleData_98_3
    (E0 : RankExcl ℂ Recs.r1327) (E1 : RankExcl ℂ Recs.r1328) (E2 : RankExcl ℂ Recs.r1329) :
    IsEmpty (OnePoleData 98 3) :=
  onePole_wired (A := 97) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_98_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(98,4)`: 9 links. -/
theorem isEmpty_onePoleData_98_4
    (E0 : RankExcl ℂ Recs.r517) (E1 : RankExcl ℂ Recs.r518) (E2 : RankExcl ℂ Recs.r519)
    (E3 : RankExcl ℂ Recs.r520) (E4 : RankExcl ℂ Recs.r521) (E5 : RankExcl ℂ Recs.r522)
    (E6 : RankExcl ℂ Recs.r523) (E7 : RankExcl ℂ Recs.r524) (E8 : RankExcl ℂ Recs.r525) :
    IsEmpty (OnePoleData 98 4) :=
  onePole_wired (A := 97) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_98_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(99,3)`: 3 links. -/
theorem isEmpty_onePoleData_99_3
    (E0 : RankExcl ℂ Recs.r1330) (E1 : RankExcl ℂ Recs.r1331) (E2 : RankExcl ℂ Recs.r1332) :
    IsEmpty (OnePoleData 99 3) :=
  onePole_wired (A := 98) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_99_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(99,4)`: 7 links. -/
theorem isEmpty_onePoleData_99_4
    (E0 : RankExcl ℂ Recs.r526) (E1 : RankExcl ℂ Recs.r527) (E2 : RankExcl ℂ Recs.r528)
    (E3 : RankExcl ℂ Recs.r529) (E4 : RankExcl ℂ Recs.r530) (E5 : RankExcl ℂ Recs.r531)
    (E6 : RankExcl ℂ Recs.r532) :
    IsEmpty (OnePoleData 99 4) :=
  onePole_wired (A := 98) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_99_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(100,3)`: 3 links. -/
theorem isEmpty_onePoleData_100_3
    (E0 : RankExcl ℂ Recs.r1333) (E1 : RankExcl ℂ Recs.r1334) (E2 : RankExcl ℂ Recs.r1335) :
    IsEmpty (OnePoleData 100 3) :=
  onePole_wired (A := 99) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_100_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(100,4)`: 6 links. -/
theorem isEmpty_onePoleData_100_4
    (E0 : RankExcl ℂ Recs.r533) (E1 : RankExcl ℂ Recs.r534) (E2 : RankExcl ℂ Recs.r535)
    (E3 : RankExcl ℂ Recs.r536) (E4 : RankExcl ℂ Recs.r537) (E5 : RankExcl ℂ Recs.r538) :
    IsEmpty (OnePoleData 100 4) :=
  onePole_wired (A := 99) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_100_4 E0 E1 E2 E3 E4 E5 hf hg hlone (by omega) (by omega))

/-- `(101,3)`: 3 links. -/
theorem isEmpty_onePoleData_101_3
    (E0 : RankExcl ℂ Recs.r1336) (E1 : RankExcl ℂ Recs.r1337) (E2 : RankExcl ℂ Recs.r1338) :
    IsEmpty (OnePoleData 101 3) :=
  onePole_wired (A := 100) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_101_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(101,4)`: 9 links. -/
theorem isEmpty_onePoleData_101_4
    (E0 : RankExcl ℂ Recs.r539) (E1 : RankExcl ℂ Recs.r540) (E2 : RankExcl ℂ Recs.r541)
    (E3 : RankExcl ℂ Recs.r542) (E4 : RankExcl ℂ Recs.r543) (E5 : RankExcl ℂ Recs.r544)
    (E6 : RankExcl ℂ Recs.r545) (E7 : RankExcl ℂ Recs.r546) (E8 : RankExcl ℂ Recs.r547) :
    IsEmpty (OnePoleData 101 4) :=
  onePole_wired (A := 100) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_101_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(102,3)`: 3 links. -/
theorem isEmpty_onePoleData_102_3
    (E0 : RankExcl ℂ Recs.r1339) (E1 : RankExcl ℂ Recs.r1340) (E2 : RankExcl ℂ Recs.r1341) :
    IsEmpty (OnePoleData 102 3) :=
  onePole_wired (A := 101) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_102_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(102,4)`: 7 links. -/
theorem isEmpty_onePoleData_102_4
    (E0 : RankExcl ℂ Recs.r548) (E1 : RankExcl ℂ Recs.r549) (E2 : RankExcl ℂ Recs.r550)
    (E3 : RankExcl ℂ Recs.r551) (E4 : RankExcl ℂ Recs.r552) (E5 : RankExcl ℂ Recs.r553)
    (E6 : RankExcl ℂ Recs.r554) :
    IsEmpty (OnePoleData 102 4) :=
  onePole_wired (A := 101) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_102_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(103,3)`: 3 links. -/
theorem isEmpty_onePoleData_103_3
    (E0 : RankExcl ℂ Recs.r1342) (E1 : RankExcl ℂ Recs.r1343) (E2 : RankExcl ℂ Recs.r1344) :
    IsEmpty (OnePoleData 103 3) :=
  onePole_wired (A := 102) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_103_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(103,4)`: 7 links. -/
theorem isEmpty_onePoleData_103_4
    (E0 : RankExcl ℂ Recs.r555) (E1 : RankExcl ℂ Recs.r556) (E2 : RankExcl ℂ Recs.r557)
    (E3 : RankExcl ℂ Recs.r558) (E4 : RankExcl ℂ Recs.r559) (E5 : RankExcl ℂ Recs.r560)
    (E6 : RankExcl ℂ Recs.r561) :
    IsEmpty (OnePoleData 103 4) :=
  onePole_wired (A := 102) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_103_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(104,3)`: 3 links. -/
theorem isEmpty_onePoleData_104_3
    (E0 : RankExcl ℂ Recs.r1345) (E1 : RankExcl ℂ Recs.r1346) (E2 : RankExcl ℂ Recs.r1347) :
    IsEmpty (OnePoleData 104 3) :=
  onePole_wired (A := 103) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_104_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(104,4)`: 9 links. -/
theorem isEmpty_onePoleData_104_4
    (E0 : RankExcl ℂ Recs.r562) (E1 : RankExcl ℂ Recs.r563) (E2 : RankExcl ℂ Recs.r564)
    (E3 : RankExcl ℂ Recs.r565) (E4 : RankExcl ℂ Recs.r566) (E5 : RankExcl ℂ Recs.r567)
    (E6 : RankExcl ℂ Recs.r568) (E7 : RankExcl ℂ Recs.r569) (E8 : RankExcl ℂ Recs.r570) :
    IsEmpty (OnePoleData 104 4) :=
  onePole_wired (A := 103) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_104_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(105,3)`: 3 links. -/
theorem isEmpty_onePoleData_105_3
    (E0 : RankExcl ℂ Recs.r1348) (E1 : RankExcl ℂ Recs.r1349) (E2 : RankExcl ℂ Recs.r1350) :
    IsEmpty (OnePoleData 105 3) :=
  onePole_wired (A := 104) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_105_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(105,4)`: 7 links. -/
theorem isEmpty_onePoleData_105_4
    (E0 : RankExcl ℂ Recs.r571) (E1 : RankExcl ℂ Recs.r572) (E2 : RankExcl ℂ Recs.r573)
    (E3 : RankExcl ℂ Recs.r574) (E4 : RankExcl ℂ Recs.r575) (E5 : RankExcl ℂ Recs.r576)
    (E6 : RankExcl ℂ Recs.r577) :
    IsEmpty (OnePoleData 105 4) :=
  onePole_wired (A := 104) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_105_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(106,3)`: 3 links. -/
theorem isEmpty_onePoleData_106_3
    (E0 : RankExcl ℂ Recs.r1351) (E1 : RankExcl ℂ Recs.r1352) (E2 : RankExcl ℂ Recs.r1353) :
    IsEmpty (OnePoleData 106 3) :=
  onePole_wired (A := 105) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_106_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(106,4)`: 7 links. -/
theorem isEmpty_onePoleData_106_4
    (E0 : RankExcl ℂ Recs.r578) (E1 : RankExcl ℂ Recs.r579) (E2 : RankExcl ℂ Recs.r580)
    (E3 : RankExcl ℂ Recs.r581) (E4 : RankExcl ℂ Recs.r582) (E5 : RankExcl ℂ Recs.r583)
    (E6 : RankExcl ℂ Recs.r584) :
    IsEmpty (OnePoleData 106 4) :=
  onePole_wired (A := 105) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_106_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(107,3)`: 3 links. -/
theorem isEmpty_onePoleData_107_3
    (E0 : RankExcl ℂ Recs.r1354) (E1 : RankExcl ℂ Recs.r1355) (E2 : RankExcl ℂ Recs.r1356) :
    IsEmpty (OnePoleData 107 3) :=
  onePole_wired (A := 106) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_107_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(107,4)`: 9 links. -/
theorem isEmpty_onePoleData_107_4
    (E0 : RankExcl ℂ Recs.r585) (E1 : RankExcl ℂ Recs.r586) (E2 : RankExcl ℂ Recs.r587)
    (E3 : RankExcl ℂ Recs.r588) (E4 : RankExcl ℂ Recs.r589) (E5 : RankExcl ℂ Recs.r590)
    (E6 : RankExcl ℂ Recs.r591) (E7 : RankExcl ℂ Recs.r592) (E8 : RankExcl ℂ Recs.r593) :
    IsEmpty (OnePoleData 107 4) :=
  onePole_wired (A := 106) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_107_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(108,3)`: 3 links. -/
theorem isEmpty_onePoleData_108_3
    (E0 : RankExcl ℂ Recs.r1357) (E1 : RankExcl ℂ Recs.r1358) (E2 : RankExcl ℂ Recs.r1359) :
    IsEmpty (OnePoleData 108 3) :=
  onePole_wired (A := 107) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_108_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(108,4)`: 7 links. -/
theorem isEmpty_onePoleData_108_4
    (E0 : RankExcl ℂ Recs.r594) (E1 : RankExcl ℂ Recs.r595) (E2 : RankExcl ℂ Recs.r596)
    (E3 : RankExcl ℂ Recs.r597) (E4 : RankExcl ℂ Recs.r598) (E5 : RankExcl ℂ Recs.r599)
    (E6 : RankExcl ℂ Recs.r600) :
    IsEmpty (OnePoleData 108 4) :=
  onePole_wired (A := 107) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_108_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(109,3)`: 3 links. -/
theorem isEmpty_onePoleData_109_3
    (E0 : RankExcl ℂ Recs.r1360) (E1 : RankExcl ℂ Recs.r1361) (E2 : RankExcl ℂ Recs.r1362) :
    IsEmpty (OnePoleData 109 3) :=
  onePole_wired (A := 108) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_109_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(109,4)`: 7 links. -/
theorem isEmpty_onePoleData_109_4
    (E0 : RankExcl ℂ Recs.r601) (E1 : RankExcl ℂ Recs.r602) (E2 : RankExcl ℂ Recs.r603)
    (E3 : RankExcl ℂ Recs.r604) (E4 : RankExcl ℂ Recs.r605) (E5 : RankExcl ℂ Recs.r606)
    (E6 : RankExcl ℂ Recs.r607) :
    IsEmpty (OnePoleData 109 4) :=
  onePole_wired (A := 108) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_109_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(110,3)`: 3 links. -/
theorem isEmpty_onePoleData_110_3
    (E0 : RankExcl ℂ Recs.r1363) (E1 : RankExcl ℂ Recs.r1364) (E2 : RankExcl ℂ Recs.r1365) :
    IsEmpty (OnePoleData 110 3) :=
  onePole_wired (A := 109) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_110_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(110,4)`: 9 links. -/
theorem isEmpty_onePoleData_110_4
    (E0 : RankExcl ℂ Recs.r608) (E1 : RankExcl ℂ Recs.r609) (E2 : RankExcl ℂ Recs.r610)
    (E3 : RankExcl ℂ Recs.r611) (E4 : RankExcl ℂ Recs.r612) (E5 : RankExcl ℂ Recs.r613)
    (E6 : RankExcl ℂ Recs.r614) (E7 : RankExcl ℂ Recs.r615) (E8 : RankExcl ℂ Recs.r616) :
    IsEmpty (OnePoleData 110 4) :=
  onePole_wired (A := 109) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_110_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(111,3)`: 3 links. -/
theorem isEmpty_onePoleData_111_3
    (E0 : RankExcl ℂ Recs.r1366) (E1 : RankExcl ℂ Recs.r1367) (E2 : RankExcl ℂ Recs.r1368) :
    IsEmpty (OnePoleData 111 3) :=
  onePole_wired (A := 110) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_111_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(111,4)`: 7 links. -/
theorem isEmpty_onePoleData_111_4
    (E0 : RankExcl ℂ Recs.r617) (E1 : RankExcl ℂ Recs.r618) (E2 : RankExcl ℂ Recs.r619)
    (E3 : RankExcl ℂ Recs.r620) (E4 : RankExcl ℂ Recs.r621) (E5 : RankExcl ℂ Recs.r622)
    (E6 : RankExcl ℂ Recs.r623) :
    IsEmpty (OnePoleData 111 4) :=
  onePole_wired (A := 110) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_111_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(112,3)`: 3 links. -/
theorem isEmpty_onePoleData_112_3
    (E0 : RankExcl ℂ Recs.r1369) (E1 : RankExcl ℂ Recs.r1370) (E2 : RankExcl ℂ Recs.r1371) :
    IsEmpty (OnePoleData 112 3) :=
  onePole_wired (A := 111) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_112_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(112,4)`: 7 links. -/
theorem isEmpty_onePoleData_112_4
    (E0 : RankExcl ℂ Recs.r624) (E1 : RankExcl ℂ Recs.r625) (E2 : RankExcl ℂ Recs.r626)
    (E3 : RankExcl ℂ Recs.r627) (E4 : RankExcl ℂ Recs.r628) (E5 : RankExcl ℂ Recs.r629)
    (E6 : RankExcl ℂ Recs.r630) :
    IsEmpty (OnePoleData 112 4) :=
  onePole_wired (A := 111) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_112_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(113,3)`: 3 links. -/
theorem isEmpty_onePoleData_113_3
    (E0 : RankExcl ℂ Recs.r1372) (E1 : RankExcl ℂ Recs.r1373) (E2 : RankExcl ℂ Recs.r1374) :
    IsEmpty (OnePoleData 113 3) :=
  onePole_wired (A := 112) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_113_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(113,4)`: 9 links. -/
theorem isEmpty_onePoleData_113_4
    (E0 : RankExcl ℂ Recs.r631) (E1 : RankExcl ℂ Recs.r632) (E2 : RankExcl ℂ Recs.r633)
    (E3 : RankExcl ℂ Recs.r634) (E4 : RankExcl ℂ Recs.r635) (E5 : RankExcl ℂ Recs.r636)
    (E6 : RankExcl ℂ Recs.r637) (E7 : RankExcl ℂ Recs.r638) (E8 : RankExcl ℂ Recs.r639) :
    IsEmpty (OnePoleData 113 4) :=
  onePole_wired (A := 112) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_113_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(114,3)`: 3 links. -/
theorem isEmpty_onePoleData_114_3
    (E0 : RankExcl ℂ Recs.r1375) (E1 : RankExcl ℂ Recs.r1376) (E2 : RankExcl ℂ Recs.r1377) :
    IsEmpty (OnePoleData 114 3) :=
  onePole_wired (A := 113) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_114_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(114,4)`: 7 links. -/
theorem isEmpty_onePoleData_114_4
    (E0 : RankExcl ℂ Recs.r640) (E1 : RankExcl ℂ Recs.r641) (E2 : RankExcl ℂ Recs.r642)
    (E3 : RankExcl ℂ Recs.r643) (E4 : RankExcl ℂ Recs.r644) (E5 : RankExcl ℂ Recs.r645)
    (E6 : RankExcl ℂ Recs.r646) :
    IsEmpty (OnePoleData 114 4) :=
  onePole_wired (A := 113) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_114_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(115,3)`: 3 links. -/
theorem isEmpty_onePoleData_115_3
    (E0 : RankExcl ℂ Recs.r1378) (E1 : RankExcl ℂ Recs.r1379) (E2 : RankExcl ℂ Recs.r1380) :
    IsEmpty (OnePoleData 115 3) :=
  onePole_wired (A := 114) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_115_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(115,4)`: 7 links. -/
theorem isEmpty_onePoleData_115_4
    (E0 : RankExcl ℂ Recs.r647) (E1 : RankExcl ℂ Recs.r648) (E2 : RankExcl ℂ Recs.r649)
    (E3 : RankExcl ℂ Recs.r650) (E4 : RankExcl ℂ Recs.r651) (E5 : RankExcl ℂ Recs.r652)
    (E6 : RankExcl ℂ Recs.r653) :
    IsEmpty (OnePoleData 115 4) :=
  onePole_wired (A := 114) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_115_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(116,3)`: 3 links. -/
theorem isEmpty_onePoleData_116_3
    (E0 : RankExcl ℂ Recs.r1381) (E1 : RankExcl ℂ Recs.r1382) (E2 : RankExcl ℂ Recs.r1383) :
    IsEmpty (OnePoleData 116 3) :=
  onePole_wired (A := 115) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_116_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(116,4)`: 9 links. -/
theorem isEmpty_onePoleData_116_4
    (E0 : RankExcl ℂ Recs.r654) (E1 : RankExcl ℂ Recs.r655) (E2 : RankExcl ℂ Recs.r656)
    (E3 : RankExcl ℂ Recs.r657) (E4 : RankExcl ℂ Recs.r658) (E5 : RankExcl ℂ Recs.r659)
    (E6 : RankExcl ℂ Recs.r660) (E7 : RankExcl ℂ Recs.r661) (E8 : RankExcl ℂ Recs.r662) :
    IsEmpty (OnePoleData 116 4) :=
  onePole_wired (A := 115) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_116_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(117,3)`: 3 links. -/
theorem isEmpty_onePoleData_117_3
    (E0 : RankExcl ℂ Recs.r1384) (E1 : RankExcl ℂ Recs.r1385) (E2 : RankExcl ℂ Recs.r1386) :
    IsEmpty (OnePoleData 117 3) :=
  onePole_wired (A := 116) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_117_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(117,4)`: 7 links. -/
theorem isEmpty_onePoleData_117_4
    (E0 : RankExcl ℂ Recs.r663) (E1 : RankExcl ℂ Recs.r664) (E2 : RankExcl ℂ Recs.r665)
    (E3 : RankExcl ℂ Recs.r666) (E4 : RankExcl ℂ Recs.r667) (E5 : RankExcl ℂ Recs.r668)
    (E6 : RankExcl ℂ Recs.r669) :
    IsEmpty (OnePoleData 117 4) :=
  onePole_wired (A := 116) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_117_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(118,3)`: 3 links. -/
theorem isEmpty_onePoleData_118_3
    (E0 : RankExcl ℂ Recs.r1387) (E1 : RankExcl ℂ Recs.r1388) (E2 : RankExcl ℂ Recs.r1389) :
    IsEmpty (OnePoleData 118 3) :=
  onePole_wired (A := 117) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_118_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(118,4)`: 7 links. -/
theorem isEmpty_onePoleData_118_4
    (E0 : RankExcl ℂ Recs.r670) (E1 : RankExcl ℂ Recs.r671) (E2 : RankExcl ℂ Recs.r672)
    (E3 : RankExcl ℂ Recs.r673) (E4 : RankExcl ℂ Recs.r674) (E5 : RankExcl ℂ Recs.r675)
    (E6 : RankExcl ℂ Recs.r676) :
    IsEmpty (OnePoleData 118 4) :=
  onePole_wired (A := 117) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_118_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(119,3)`: 3 links. -/
theorem isEmpty_onePoleData_119_3
    (E0 : RankExcl ℂ Recs.r1390) (E1 : RankExcl ℂ Recs.r1391) (E2 : RankExcl ℂ Recs.r1392) :
    IsEmpty (OnePoleData 119 3) :=
  onePole_wired (A := 118) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_119_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(119,4)`: 9 links. -/
theorem isEmpty_onePoleData_119_4
    (E0 : RankExcl ℂ Recs.r677) (E1 : RankExcl ℂ Recs.r678) (E2 : RankExcl ℂ Recs.r679)
    (E3 : RankExcl ℂ Recs.r680) (E4 : RankExcl ℂ Recs.r681) (E5 : RankExcl ℂ Recs.r682)
    (E6 : RankExcl ℂ Recs.r683) (E7 : RankExcl ℂ Recs.r684) (E8 : RankExcl ℂ Recs.r685) :
    IsEmpty (OnePoleData 119 4) :=
  onePole_wired (A := 118) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_119_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(120,3)`: 3 links. -/
theorem isEmpty_onePoleData_120_3
    (E0 : RankExcl ℂ Recs.r1393) (E1 : RankExcl ℂ Recs.r1394) (E2 : RankExcl ℂ Recs.r1395) :
    IsEmpty (OnePoleData 120 3) :=
  onePole_wired (A := 119) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_120_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(120,4)`: 7 links. -/
theorem isEmpty_onePoleData_120_4
    (E0 : RankExcl ℂ Recs.r686) (E1 : RankExcl ℂ Recs.r687) (E2 : RankExcl ℂ Recs.r688)
    (E3 : RankExcl ℂ Recs.r689) (E4 : RankExcl ℂ Recs.r690) (E5 : RankExcl ℂ Recs.r691)
    (E6 : RankExcl ℂ Recs.r692) :
    IsEmpty (OnePoleData 120 4) :=
  onePole_wired (A := 119) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_120_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(121,3)`: 3 links. -/
theorem isEmpty_onePoleData_121_3
    (E0 : RankExcl ℂ Recs.r1396) (E1 : RankExcl ℂ Recs.r1397) (E2 : RankExcl ℂ Recs.r1398) :
    IsEmpty (OnePoleData 121 3) :=
  onePole_wired (A := 120) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_121_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(121,4)`: 7 links. -/
theorem isEmpty_onePoleData_121_4
    (E0 : RankExcl ℂ Recs.r693) (E1 : RankExcl ℂ Recs.r694) (E2 : RankExcl ℂ Recs.r695)
    (E3 : RankExcl ℂ Recs.r696) (E4 : RankExcl ℂ Recs.r697) (E5 : RankExcl ℂ Recs.r698)
    (E6 : RankExcl ℂ Recs.r699) :
    IsEmpty (OnePoleData 121 4) :=
  onePole_wired (A := 120) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_121_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(122,3)`: 3 links. -/
theorem isEmpty_onePoleData_122_3
    (E0 : RankExcl ℂ Recs.r1399) (E1 : RankExcl ℂ Recs.r1400) (E2 : RankExcl ℂ Recs.r1401) :
    IsEmpty (OnePoleData 122 3) :=
  onePole_wired (A := 121) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_122_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(122,4)`: 9 links. -/
theorem isEmpty_onePoleData_122_4
    (E0 : RankExcl ℂ Recs.r700) (E1 : RankExcl ℂ Recs.r701) (E2 : RankExcl ℂ Recs.r702)
    (E3 : RankExcl ℂ Recs.r703) (E4 : RankExcl ℂ Recs.r704) (E5 : RankExcl ℂ Recs.r705)
    (E6 : RankExcl ℂ Recs.r706) (E7 : RankExcl ℂ Recs.r707) (E8 : RankExcl ℂ Recs.r708) :
    IsEmpty (OnePoleData 122 4) :=
  onePole_wired (A := 121) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_122_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(123,3)`: 3 links. -/
theorem isEmpty_onePoleData_123_3
    (E0 : RankExcl ℂ Recs.r1402) (E1 : RankExcl ℂ Recs.r1403) (E2 : RankExcl ℂ Recs.r1404) :
    IsEmpty (OnePoleData 123 3) :=
  onePole_wired (A := 122) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_123_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(123,4)`: 8 links. -/
theorem isEmpty_onePoleData_123_4
    (E0 : RankExcl ℂ Recs.r709) (E1 : RankExcl ℂ Recs.r710) (E2 : RankExcl ℂ Recs.r711)
    (E3 : RankExcl ℂ Recs.r712) (E4 : RankExcl ℂ Recs.r713) (E5 : RankExcl ℂ Recs.r714)
    (E6 : RankExcl ℂ Recs.r715) (E7 : RankExcl ℂ Recs.r716) :
    IsEmpty (OnePoleData 123 4) :=
  onePole_wired (A := 122) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_123_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(124,3)`: 3 links. -/
theorem isEmpty_onePoleData_124_3
    (E0 : RankExcl ℂ Recs.r1405) (E1 : RankExcl ℂ Recs.r1406) (E2 : RankExcl ℂ Recs.r1407) :
    IsEmpty (OnePoleData 124 3) :=
  onePole_wired (A := 123) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_124_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(124,4)`: 7 links. -/
theorem isEmpty_onePoleData_124_4
    (E0 : RankExcl ℂ Recs.r717) (E1 : RankExcl ℂ Recs.r718) (E2 : RankExcl ℂ Recs.r719)
    (E3 : RankExcl ℂ Recs.r720) (E4 : RankExcl ℂ Recs.r721) (E5 : RankExcl ℂ Recs.r722)
    (E6 : RankExcl ℂ Recs.r723) :
    IsEmpty (OnePoleData 124 4) :=
  onePole_wired (A := 123) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_124_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(125,3)`: 3 links. -/
theorem isEmpty_onePoleData_125_3
    (E0 : RankExcl ℂ Recs.r1408) (E1 : RankExcl ℂ Recs.r1409) (E2 : RankExcl ℂ Recs.r1410) :
    IsEmpty (OnePoleData 125 3) :=
  onePole_wired (A := 124) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_125_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(125,4)`: 9 links. -/
theorem isEmpty_onePoleData_125_4
    (E0 : RankExcl ℂ Recs.r724) (E1 : RankExcl ℂ Recs.r725) (E2 : RankExcl ℂ Recs.r726)
    (E3 : RankExcl ℂ Recs.r727) (E4 : RankExcl ℂ Recs.r728) (E5 : RankExcl ℂ Recs.r729)
    (E6 : RankExcl ℂ Recs.r730) (E7 : RankExcl ℂ Recs.r731) (E8 : RankExcl ℂ Recs.r732) :
    IsEmpty (OnePoleData 125 4) :=
  onePole_wired (A := 124) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_125_4 E0 E1 E2 E3 E4 E5 E6 E7 E8 hf hg hlone (by omega) (by omega))

/-- `(126,3)`: 3 links. -/
theorem isEmpty_onePoleData_126_3
    (E0 : RankExcl ℂ Recs.r1411) (E1 : RankExcl ℂ Recs.r1412) (E2 : RankExcl ℂ Recs.r1413) :
    IsEmpty (OnePoleData 126 3) :=
  onePole_wired (A := 125) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_126_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(126,4)`: 8 links. -/
theorem isEmpty_onePoleData_126_4
    (E0 : RankExcl ℂ Recs.r733) (E1 : RankExcl ℂ Recs.r734) (E2 : RankExcl ℂ Recs.r735)
    (E3 : RankExcl ℂ Recs.r736) (E4 : RankExcl ℂ Recs.r737) (E5 : RankExcl ℂ Recs.r738)
    (E6 : RankExcl ℂ Recs.r739) (E7 : RankExcl ℂ Recs.r740) :
    IsEmpty (OnePoleData 126 4) :=
  onePole_wired (A := 125) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_126_4 E0 E1 E2 E3 E4 E5 E6 E7 hf hg hlone (by omega) (by omega))

/-- `(127,3)`: 3 links. -/
theorem isEmpty_onePoleData_127_3
    (E0 : RankExcl ℂ Recs.r1414) (E1 : RankExcl ℂ Recs.r1415) (E2 : RankExcl ℂ Recs.r1416) :
    IsEmpty (OnePoleData 127 3) :=
  onePole_wired (A := 126) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_127_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(127,4)`: 7 links. -/
theorem isEmpty_onePoleData_127_4
    (E0 : RankExcl ℂ Recs.r741) (E1 : RankExcl ℂ Recs.r742) (E2 : RankExcl ℂ Recs.r743)
    (E3 : RankExcl ℂ Recs.r744) (E4 : RankExcl ℂ Recs.r745) (E5 : RankExcl ℂ Recs.r746)
    (E6 : RankExcl ℂ Recs.r747) :
    IsEmpty (OnePoleData 127 4) :=
  onePole_wired (A := 126) (B := 3) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_127_4 E0 E1 E2 E3 E4 E5 E6 hf hg hlone (by omega) (by omega))

/-- `(128,3)`: 3 links. -/
theorem isEmpty_onePoleData_128_3
    (E0 : RankExcl ℂ Recs.r1417) (E1 : RankExcl ℂ Recs.r1418) (E2 : RankExcl ℂ Recs.r1419) :
    IsEmpty (OnePoleData 128 3) :=
  onePole_wired (A := 127) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_128_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(129,3)`: 3 links. -/
theorem isEmpty_onePoleData_129_3
    (E0 : RankExcl ℂ Recs.r1420) (E1 : RankExcl ℂ Recs.r1421) (E2 : RankExcl ℂ Recs.r1422) :
    IsEmpty (OnePoleData 129 3) :=
  onePole_wired (A := 128) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_129_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(130,3)`: 3 links. -/
theorem isEmpty_onePoleData_130_3
    (E0 : RankExcl ℂ Recs.r1423) (E1 : RankExcl ℂ Recs.r1424) (E2 : RankExcl ℂ Recs.r1425) :
    IsEmpty (OnePoleData 130 3) :=
  onePole_wired (A := 129) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_130_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(131,3)`: 3 links. -/
theorem isEmpty_onePoleData_131_3
    (E0 : RankExcl ℂ Recs.r1426) (E1 : RankExcl ℂ Recs.r1427) (E2 : RankExcl ℂ Recs.r1428) :
    IsEmpty (OnePoleData 131 3) :=
  onePole_wired (A := 130) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_131_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(132,3)`: 3 links. -/
theorem isEmpty_onePoleData_132_3
    (E0 : RankExcl ℂ Recs.r1429) (E1 : RankExcl ℂ Recs.r1430) (E2 : RankExcl ℂ Recs.r1431) :
    IsEmpty (OnePoleData 132 3) :=
  onePole_wired (A := 131) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_132_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(133,3)`: 3 links. -/
theorem isEmpty_onePoleData_133_3
    (E0 : RankExcl ℂ Recs.r1432) (E1 : RankExcl ℂ Recs.r1433) (E2 : RankExcl ℂ Recs.r1434) :
    IsEmpty (OnePoleData 133 3) :=
  onePole_wired (A := 132) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_133_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(134,3)`: 3 links. -/
theorem isEmpty_onePoleData_134_3
    (E0 : RankExcl ℂ Recs.r1435) (E1 : RankExcl ℂ Recs.r1436) (E2 : RankExcl ℂ Recs.r1437) :
    IsEmpty (OnePoleData 134 3) :=
  onePole_wired (A := 133) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_134_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(135,3)`: 3 links. -/
theorem isEmpty_onePoleData_135_3
    (E0 : RankExcl ℂ Recs.r1438) (E1 : RankExcl ℂ Recs.r1439) (E2 : RankExcl ℂ Recs.r1440) :
    IsEmpty (OnePoleData 135 3) :=
  onePole_wired (A := 134) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_135_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(136,3)`: 3 links. -/
theorem isEmpty_onePoleData_136_3
    (E0 : RankExcl ℂ Recs.r1441) (E1 : RankExcl ℂ Recs.r1442) (E2 : RankExcl ℂ Recs.r1443) :
    IsEmpty (OnePoleData 136 3) :=
  onePole_wired (A := 135) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_136_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(137,3)`: 3 links. -/
theorem isEmpty_onePoleData_137_3
    (E0 : RankExcl ℂ Recs.r1444) (E1 : RankExcl ℂ Recs.r1445) (E2 : RankExcl ℂ Recs.r1446) :
    IsEmpty (OnePoleData 137 3) :=
  onePole_wired (A := 136) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_137_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(138,3)`: 3 links. -/
theorem isEmpty_onePoleData_138_3
    (E0 : RankExcl ℂ Recs.r1447) (E1 : RankExcl ℂ Recs.r1448) (E2 : RankExcl ℂ Recs.r1449) :
    IsEmpty (OnePoleData 138 3) :=
  onePole_wired (A := 137) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_138_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(139,3)`: 3 links. -/
theorem isEmpty_onePoleData_139_3
    (E0 : RankExcl ℂ Recs.r1450) (E1 : RankExcl ℂ Recs.r1451) (E2 : RankExcl ℂ Recs.r1452) :
    IsEmpty (OnePoleData 139 3) :=
  onePole_wired (A := 138) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_139_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(140,3)`: 3 links. -/
theorem isEmpty_onePoleData_140_3
    (E0 : RankExcl ℂ Recs.r1453) (E1 : RankExcl ℂ Recs.r1454) (E2 : RankExcl ℂ Recs.r1455) :
    IsEmpty (OnePoleData 140 3) :=
  onePole_wired (A := 139) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_140_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(141,3)`: 3 links. -/
theorem isEmpty_onePoleData_141_3
    (E0 : RankExcl ℂ Recs.r1456) (E1 : RankExcl ℂ Recs.r1457) (E2 : RankExcl ℂ Recs.r1458) :
    IsEmpty (OnePoleData 141 3) :=
  onePole_wired (A := 140) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_141_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(142,3)`: 3 links. -/
theorem isEmpty_onePoleData_142_3
    (E0 : RankExcl ℂ Recs.r1459) (E1 : RankExcl ℂ Recs.r1460) (E2 : RankExcl ℂ Recs.r1461) :
    IsEmpty (OnePoleData 142 3) :=
  onePole_wired (A := 141) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_142_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(143,3)`: 3 links. -/
theorem isEmpty_onePoleData_143_3
    (E0 : RankExcl ℂ Recs.r1462) (E1 : RankExcl ℂ Recs.r1463) (E2 : RankExcl ℂ Recs.r1464) :
    IsEmpty (OnePoleData 143 3) :=
  onePole_wired (A := 142) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_143_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(144,3)`: 3 links. -/
theorem isEmpty_onePoleData_144_3
    (E0 : RankExcl ℂ Recs.r1465) (E1 : RankExcl ℂ Recs.r1466) (E2 : RankExcl ℂ Recs.r1467) :
    IsEmpty (OnePoleData 144 3) :=
  onePole_wired (A := 143) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_144_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(145,3)`: 3 links. -/
theorem isEmpty_onePoleData_145_3
    (E0 : RankExcl ℂ Recs.r1468) (E1 : RankExcl ℂ Recs.r1469) (E2 : RankExcl ℂ Recs.r1470) :
    IsEmpty (OnePoleData 145 3) :=
  onePole_wired (A := 144) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_145_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(146,3)`: 3 links. -/
theorem isEmpty_onePoleData_146_3
    (E0 : RankExcl ℂ Recs.r1471) (E1 : RankExcl ℂ Recs.r1472) (E2 : RankExcl ℂ Recs.r1473) :
    IsEmpty (OnePoleData 146 3) :=
  onePole_wired (A := 145) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_146_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(147,3)`: 3 links. -/
theorem isEmpty_onePoleData_147_3
    (E0 : RankExcl ℂ Recs.r1474) (E1 : RankExcl ℂ Recs.r1475) (E2 : RankExcl ℂ Recs.r1476) :
    IsEmpty (OnePoleData 147 3) :=
  onePole_wired (A := 146) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_147_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(148,3)`: 3 links. -/
theorem isEmpty_onePoleData_148_3
    (E0 : RankExcl ℂ Recs.r1477) (E1 : RankExcl ℂ Recs.r1478) (E2 : RankExcl ℂ Recs.r1479) :
    IsEmpty (OnePoleData 148 3) :=
  onePole_wired (A := 147) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_148_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(149,3)`: 3 links. -/
theorem isEmpty_onePoleData_149_3
    (E0 : RankExcl ℂ Recs.r1480) (E1 : RankExcl ℂ Recs.r1481) (E2 : RankExcl ℂ Recs.r1482) :
    IsEmpty (OnePoleData 149 3) :=
  onePole_wired (A := 148) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_149_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(150,3)`: 3 links. -/
theorem isEmpty_onePoleData_150_3
    (E0 : RankExcl ℂ Recs.r1483) (E1 : RankExcl ℂ Recs.r1484) (E2 : RankExcl ℂ Recs.r1485) :
    IsEmpty (OnePoleData 150 3) :=
  onePole_wired (A := 149) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_150_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(151,3)`: 3 links. -/
theorem isEmpty_onePoleData_151_3
    (E0 : RankExcl ℂ Recs.r1486) (E1 : RankExcl ℂ Recs.r1487) (E2 : RankExcl ℂ Recs.r1488) :
    IsEmpty (OnePoleData 151 3) :=
  onePole_wired (A := 150) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_151_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(152,3)`: 3 links. -/
theorem isEmpty_onePoleData_152_3
    (E0 : RankExcl ℂ Recs.r1489) (E1 : RankExcl ℂ Recs.r1490) (E2 : RankExcl ℂ Recs.r1491) :
    IsEmpty (OnePoleData 152 3) :=
  onePole_wired (A := 151) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_152_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(153,3)`: 3 links. -/
theorem isEmpty_onePoleData_153_3
    (E0 : RankExcl ℂ Recs.r1492) (E1 : RankExcl ℂ Recs.r1493) (E2 : RankExcl ℂ Recs.r1494) :
    IsEmpty (OnePoleData 153 3) :=
  onePole_wired (A := 152) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_153_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(154,3)`: 3 links. -/
theorem isEmpty_onePoleData_154_3
    (E0 : RankExcl ℂ Recs.r1495) (E1 : RankExcl ℂ Recs.r1496) (E2 : RankExcl ℂ Recs.r1497) :
    IsEmpty (OnePoleData 154 3) :=
  onePole_wired (A := 153) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_154_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(155,3)`: 3 links. -/
theorem isEmpty_onePoleData_155_3
    (E0 : RankExcl ℂ Recs.r1498) (E1 : RankExcl ℂ Recs.r1499) (E2 : RankExcl ℂ Recs.r1500) :
    IsEmpty (OnePoleData 155 3) :=
  onePole_wired (A := 154) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_155_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(156,3)`: 3 links. -/
theorem isEmpty_onePoleData_156_3
    (E0 : RankExcl ℂ Recs.r1501) (E1 : RankExcl ℂ Recs.r1502) (E2 : RankExcl ℂ Recs.r1503) :
    IsEmpty (OnePoleData 156 3) :=
  onePole_wired (A := 155) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_156_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(157,3)`: 3 links. -/
theorem isEmpty_onePoleData_157_3
    (E0 : RankExcl ℂ Recs.r1504) (E1 : RankExcl ℂ Recs.r1505) (E2 : RankExcl ℂ Recs.r1506) :
    IsEmpty (OnePoleData 157 3) :=
  onePole_wired (A := 156) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_157_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(158,3)`: 3 links. -/
theorem isEmpty_onePoleData_158_3
    (E0 : RankExcl ℂ Recs.r1507) (E1 : RankExcl ℂ Recs.r1508) (E2 : RankExcl ℂ Recs.r1509) :
    IsEmpty (OnePoleData 158 3) :=
  onePole_wired (A := 157) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_158_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(159,3)`: 3 links. -/
theorem isEmpty_onePoleData_159_3
    (E0 : RankExcl ℂ Recs.r1510) (E1 : RankExcl ℂ Recs.r1511) (E2 : RankExcl ℂ Recs.r1512) :
    IsEmpty (OnePoleData 159 3) :=
  onePole_wired (A := 158) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_159_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(160,3)`: 3 links. -/
theorem isEmpty_onePoleData_160_3
    (E0 : RankExcl ℂ Recs.r1513) (E1 : RankExcl ℂ Recs.r1514) (E2 : RankExcl ℂ Recs.r1515) :
    IsEmpty (OnePoleData 160 3) :=
  onePole_wired (A := 159) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_160_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(161,3)`: 3 links. -/
theorem isEmpty_onePoleData_161_3
    (E0 : RankExcl ℂ Recs.r1516) (E1 : RankExcl ℂ Recs.r1517) (E2 : RankExcl ℂ Recs.r1518) :
    IsEmpty (OnePoleData 161 3) :=
  onePole_wired (A := 160) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_161_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(162,3)`: 3 links. -/
theorem isEmpty_onePoleData_162_3
    (E0 : RankExcl ℂ Recs.r1519) (E1 : RankExcl ℂ Recs.r1520) (E2 : RankExcl ℂ Recs.r1521) :
    IsEmpty (OnePoleData 162 3) :=
  onePole_wired (A := 161) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_162_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(163,3)`: 3 links. -/
theorem isEmpty_onePoleData_163_3
    (E0 : RankExcl ℂ Recs.r1522) (E1 : RankExcl ℂ Recs.r1523) (E2 : RankExcl ℂ Recs.r1524) :
    IsEmpty (OnePoleData 163 3) :=
  onePole_wired (A := 162) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_163_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(164,3)`: 3 links. -/
theorem isEmpty_onePoleData_164_3
    (E0 : RankExcl ℂ Recs.r1525) (E1 : RankExcl ℂ Recs.r1526) (E2 : RankExcl ℂ Recs.r1527) :
    IsEmpty (OnePoleData 164 3) :=
  onePole_wired (A := 163) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_164_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(165,3)`: 3 links. -/
theorem isEmpty_onePoleData_165_3
    (E0 : RankExcl ℂ Recs.r1528) (E1 : RankExcl ℂ Recs.r1529) (E2 : RankExcl ℂ Recs.r1530) :
    IsEmpty (OnePoleData 165 3) :=
  onePole_wired (A := 164) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_165_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(166,3)`: 3 links. -/
theorem isEmpty_onePoleData_166_3
    (E0 : RankExcl ℂ Recs.r1531) (E1 : RankExcl ℂ Recs.r1532) (E2 : RankExcl ℂ Recs.r1533) :
    IsEmpty (OnePoleData 166 3) :=
  onePole_wired (A := 165) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_166_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(167,3)`: 3 links. -/
theorem isEmpty_onePoleData_167_3
    (E0 : RankExcl ℂ Recs.r1534) (E1 : RankExcl ℂ Recs.r1535) (E2 : RankExcl ℂ Recs.r1536) :
    IsEmpty (OnePoleData 167 3) :=
  onePole_wired (A := 166) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_167_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(168,3)`: 3 links. -/
theorem isEmpty_onePoleData_168_3
    (E0 : RankExcl ℂ Recs.r1537) (E1 : RankExcl ℂ Recs.r1538) (E2 : RankExcl ℂ Recs.r1539) :
    IsEmpty (OnePoleData 168 3) :=
  onePole_wired (A := 167) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_168_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(169,3)`: 3 links. -/
theorem isEmpty_onePoleData_169_3
    (E0 : RankExcl ℂ Recs.r1540) (E1 : RankExcl ℂ Recs.r1541) (E2 : RankExcl ℂ Recs.r1542) :
    IsEmpty (OnePoleData 169 3) :=
  onePole_wired (A := 168) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_169_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(170,3)`: 3 links. -/
theorem isEmpty_onePoleData_170_3
    (E0 : RankExcl ℂ Recs.r1543) (E1 : RankExcl ℂ Recs.r1544) (E2 : RankExcl ℂ Recs.r1545) :
    IsEmpty (OnePoleData 170 3) :=
  onePole_wired (A := 169) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_170_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(171,3)`: 3 links. -/
theorem isEmpty_onePoleData_171_3
    (E0 : RankExcl ℂ Recs.r1546) (E1 : RankExcl ℂ Recs.r1547) (E2 : RankExcl ℂ Recs.r1548) :
    IsEmpty (OnePoleData 171 3) :=
  onePole_wired (A := 170) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_171_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(172,3)`: 3 links. -/
theorem isEmpty_onePoleData_172_3
    (E0 : RankExcl ℂ Recs.r1549) (E1 : RankExcl ℂ Recs.r1550) (E2 : RankExcl ℂ Recs.r1551) :
    IsEmpty (OnePoleData 172 3) :=
  onePole_wired (A := 171) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_172_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(173,3)`: 3 links. -/
theorem isEmpty_onePoleData_173_3
    (E0 : RankExcl ℂ Recs.r1552) (E1 : RankExcl ℂ Recs.r1553) (E2 : RankExcl ℂ Recs.r1554) :
    IsEmpty (OnePoleData 173 3) :=
  onePole_wired (A := 172) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_173_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(174,3)`: 3 links. -/
theorem isEmpty_onePoleData_174_3
    (E0 : RankExcl ℂ Recs.r1555) (E1 : RankExcl ℂ Recs.r1556) (E2 : RankExcl ℂ Recs.r1557) :
    IsEmpty (OnePoleData 174 3) :=
  onePole_wired (A := 173) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_174_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(175,3)`: 3 links. -/
theorem isEmpty_onePoleData_175_3
    (E0 : RankExcl ℂ Recs.r1558) (E1 : RankExcl ℂ Recs.r1559) (E2 : RankExcl ℂ Recs.r1560) :
    IsEmpty (OnePoleData 175 3) :=
  onePole_wired (A := 174) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_175_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(176,3)`: 3 links. -/
theorem isEmpty_onePoleData_176_3
    (E0 : RankExcl ℂ Recs.r1561) (E1 : RankExcl ℂ Recs.r1562) (E2 : RankExcl ℂ Recs.r1563) :
    IsEmpty (OnePoleData 176 3) :=
  onePole_wired (A := 175) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_176_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(177,3)`: 3 links. -/
theorem isEmpty_onePoleData_177_3
    (E0 : RankExcl ℂ Recs.r1564) (E1 : RankExcl ℂ Recs.r1565) (E2 : RankExcl ℂ Recs.r1566) :
    IsEmpty (OnePoleData 177 3) :=
  onePole_wired (A := 176) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_177_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(178,3)`: 3 links. -/
theorem isEmpty_onePoleData_178_3
    (E0 : RankExcl ℂ Recs.r1567) (E1 : RankExcl ℂ Recs.r1568) (E2 : RankExcl ℂ Recs.r1569) :
    IsEmpty (OnePoleData 178 3) :=
  onePole_wired (A := 177) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_178_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(179,3)`: 3 links. -/
theorem isEmpty_onePoleData_179_3
    (E0 : RankExcl ℂ Recs.r1570) (E1 : RankExcl ℂ Recs.r1571) (E2 : RankExcl ℂ Recs.r1572) :
    IsEmpty (OnePoleData 179 3) :=
  onePole_wired (A := 178) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_179_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(180,3)`: 3 links. -/
theorem isEmpty_onePoleData_180_3
    (E0 : RankExcl ℂ Recs.r1573) (E1 : RankExcl ℂ Recs.r1574) (E2 : RankExcl ℂ Recs.r1575) :
    IsEmpty (OnePoleData 180 3) :=
  onePole_wired (A := 179) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_180_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(181,3)`: 3 links. -/
theorem isEmpty_onePoleData_181_3
    (E0 : RankExcl ℂ Recs.r1576) (E1 : RankExcl ℂ Recs.r1577) (E2 : RankExcl ℂ Recs.r1578) :
    IsEmpty (OnePoleData 181 3) :=
  onePole_wired (A := 180) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_181_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(182,3)`: 3 links. -/
theorem isEmpty_onePoleData_182_3
    (E0 : RankExcl ℂ Recs.r1579) (E1 : RankExcl ℂ Recs.r1580) (E2 : RankExcl ℂ Recs.r1581) :
    IsEmpty (OnePoleData 182 3) :=
  onePole_wired (A := 181) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_182_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(183,3)`: 3 links. -/
theorem isEmpty_onePoleData_183_3
    (E0 : RankExcl ℂ Recs.r1582) (E1 : RankExcl ℂ Recs.r1583) (E2 : RankExcl ℂ Recs.r1584) :
    IsEmpty (OnePoleData 183 3) :=
  onePole_wired (A := 182) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_183_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(184,3)`: 3 links. -/
theorem isEmpty_onePoleData_184_3
    (E0 : RankExcl ℂ Recs.r1585) (E1 : RankExcl ℂ Recs.r1586) (E2 : RankExcl ℂ Recs.r1587) :
    IsEmpty (OnePoleData 184 3) :=
  onePole_wired (A := 183) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_184_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(185,3)`: 3 links. -/
theorem isEmpty_onePoleData_185_3
    (E0 : RankExcl ℂ Recs.r1588) (E1 : RankExcl ℂ Recs.r1589) (E2 : RankExcl ℂ Recs.r1590) :
    IsEmpty (OnePoleData 185 3) :=
  onePole_wired (A := 184) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_185_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(186,3)`: 3 links. -/
theorem isEmpty_onePoleData_186_3
    (E0 : RankExcl ℂ Recs.r1591) (E1 : RankExcl ℂ Recs.r1592) (E2 : RankExcl ℂ Recs.r1593) :
    IsEmpty (OnePoleData 186 3) :=
  onePole_wired (A := 185) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_186_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(187,3)`: 3 links. -/
theorem isEmpty_onePoleData_187_3
    (E0 : RankExcl ℂ Recs.r1594) (E1 : RankExcl ℂ Recs.r1595) (E2 : RankExcl ℂ Recs.r1596) :
    IsEmpty (OnePoleData 187 3) :=
  onePole_wired (A := 186) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_187_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(188,3)`: 3 links. -/
theorem isEmpty_onePoleData_188_3
    (E0 : RankExcl ℂ Recs.r1597) (E1 : RankExcl ℂ Recs.r1598) (E2 : RankExcl ℂ Recs.r1599) :
    IsEmpty (OnePoleData 188 3) :=
  onePole_wired (A := 187) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_188_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(189,3)`: 3 links. -/
theorem isEmpty_onePoleData_189_3
    (E0 : RankExcl ℂ Recs.r1600) (E1 : RankExcl ℂ Recs.r1601) (E2 : RankExcl ℂ Recs.r1602) :
    IsEmpty (OnePoleData 189 3) :=
  onePole_wired (A := 188) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_189_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(190,3)`: 3 links. -/
theorem isEmpty_onePoleData_190_3
    (E0 : RankExcl ℂ Recs.r1603) (E1 : RankExcl ℂ Recs.r1604) (E2 : RankExcl ℂ Recs.r1605) :
    IsEmpty (OnePoleData 190 3) :=
  onePole_wired (A := 189) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_190_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(191,3)`: 3 links. -/
theorem isEmpty_onePoleData_191_3
    (E0 : RankExcl ℂ Recs.r1606) (E1 : RankExcl ℂ Recs.r1607) (E2 : RankExcl ℂ Recs.r1608) :
    IsEmpty (OnePoleData 191 3) :=
  onePole_wired (A := 190) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_191_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(192,3)`: 3 links. -/
theorem isEmpty_onePoleData_192_3
    (E0 : RankExcl ℂ Recs.r1609) (E1 : RankExcl ℂ Recs.r1610) (E2 : RankExcl ℂ Recs.r1611) :
    IsEmpty (OnePoleData 192 3) :=
  onePole_wired (A := 191) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_192_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(193,3)`: 3 links. -/
theorem isEmpty_onePoleData_193_3
    (E0 : RankExcl ℂ Recs.r1612) (E1 : RankExcl ℂ Recs.r1613) (E2 : RankExcl ℂ Recs.r1614) :
    IsEmpty (OnePoleData 193 3) :=
  onePole_wired (A := 192) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_193_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(194,3)`: 3 links. -/
theorem isEmpty_onePoleData_194_3
    (E0 : RankExcl ℂ Recs.r1615) (E1 : RankExcl ℂ Recs.r1616) (E2 : RankExcl ℂ Recs.r1617) :
    IsEmpty (OnePoleData 194 3) :=
  onePole_wired (A := 193) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_194_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(195,3)`: 3 links. -/
theorem isEmpty_onePoleData_195_3
    (E0 : RankExcl ℂ Recs.r1618) (E1 : RankExcl ℂ Recs.r1619) (E2 : RankExcl ℂ Recs.r1620) :
    IsEmpty (OnePoleData 195 3) :=
  onePole_wired (A := 194) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_195_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

/-- `(196,3)`: 3 links. -/
theorem isEmpty_onePoleData_196_3
    (E0 : RankExcl ℂ Recs.r1621) (E1 : RankExcl ℂ Recs.r1622) (E2 : RankExcl ℂ Recs.r1623) :
    IsEmpty (OnePoleData 196 3) :=
  onePole_wired (A := 195) (B := 2) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ hf hg _ hlone h1 h2 h3 =>
      Wire.wired_196_3 E0 E1 E2 hf hg hlone (by omega) (by omega))

end JSP773.DUnSeal
