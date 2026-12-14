import JSP773.TriReal
import JSP773.Cert.TriH000
import JSP773.Cert.TriH001
import JSP773.Cert.TriH002
import JSP773.Cert.TriH003
import JSP773.Cert.TriH004
import JSP773.Cert.TriH005
import JSP773.Cert.TriH006
import JSP773.Cert.TriH007
import JSP773.Cert.TriH008
import JSP773.Cert.TriH009
import JSP773.Cert.TriH010
import JSP773.Cert.TriH011
import JSP773.Cert.TriH012
import JSP773.Cert.TriH013
import JSP773.Cert.TriH014
import JSP773.Cert.TriH015
import JSP773.Cert.TriH016
import JSP773.Cert.TriH017
import JSP773.Cert.TriH018
import JSP773.Cert.TriH019
import JSP773.Cert.TriH020
import JSP773.Cert.TriH021
import JSP773.Cert.TriH022
import JSP773.Cert.TriH023
import JSP773.Cert.TriH024
import JSP773.Cert.TriH025
import JSP773.Cert.TriH027
import JSP773.Cert.TriH028
import JSP773.Cert.TriH029
import JSP773.Cert.TriH030
import JSP773.Cert.TriH031
import JSP773.Cert.TriH032
import JSP773.Cert.TriH033
import JSP773.Cert.TriH034
import JSP773.Cert.TriH035
import JSP773.Cert.TriH036
import JSP773.Cert.TriH037
import JSP773.Cert.TriH038
import JSP773.Cert.TriH039
import JSP773.Cert.TriH040
import JSP773.Cert.TriH041
import JSP773.Cert.TriH042
import JSP773.Cert.TriH122
import JSP773.Cert.TriH123
import JSP773.Cert.TriH124
import JSP773.Cert.TriH125

namespace JSP773.TriLink
open JSP773.DChain JSP773.Cert JSP773.DFiniteSlope

private theorem data0 : CheckedMarks Recs.s0 TriDI000.cert :=
  ⟨TriH000.certWFX_000, TriH000.sideMarkOK_F, TriH000.sideMarkOK_G, ⟨64, TriH000.bndOK_000⟩, Or.inl TriH000.marksG_000⟩
theorem one_s0 : SmallIdExcl ℂ Recs.s0 := ready0.small data0 (by decide) (by decide)
theorem two_s0 : TwoLink 4 3 (srecLink Recs.s0) := ready0.laurent data0
#check one_s0
#print axioms one_s0
#check two_s0
#print axioms two_s0

private theorem data1 : CheckedMarks Recs.s1 TriDI001.cert :=
  ⟨TriH001.certWFX_001, TriH001.sideMarkOK_F, TriH001.sideMarkOK_G, ⟨64, TriH001.bndOK_001⟩, Or.inl TriH001.marksG_001⟩
theorem one_s1 : SmallIdExcl ℂ Recs.s1 := ready1.small data1 (by decide) (by decide)
theorem two_s1 : TwoLink 4 3 (srecLink Recs.s1) := ready1.laurent data1
#check one_s1
#print axioms one_s1
#check two_s1
#print axioms two_s1

private theorem data2 : CheckedMarks Recs.s2 TriDI002.cert :=
  ⟨TriH002.certWFX_002, TriH002.sideMarkOK_F, TriH002.sideMarkOK_G, ⟨64, TriH002.bndOK_002⟩, Or.inr TriH002.marksG_002⟩
theorem one_s2 : SmallIdExcl ℂ Recs.s2 := ready2.small data2 (by decide) (by decide)
theorem two_s2 : TwoLink 4 3 (srecLink Recs.s2) := ready2.laurent data2
#check one_s2
#print axioms one_s2
#check two_s2
#print axioms two_s2

private theorem data3 : CheckedMarks Recs.s3 TriDI003.cert :=
  ⟨TriH003.certWFX_003, TriH003.sideMarkOK_F, TriH003.sideMarkOK_G, ⟨64, TriH003.bndOK_003⟩, Or.inr TriH003.marksG_003⟩
theorem one_s3 : SmallIdExcl ℂ Recs.s3 := ready3.small data3 (by decide) (by decide)
theorem two_s3 : TwoLink 4 3 (srecLink Recs.s3) := ready3.laurent data3
#check one_s3
#print axioms one_s3
#check two_s3
#print axioms two_s3

private theorem data4 : CheckedMarks Recs.s4 TriDI004.cert :=
  ⟨TriH004.certWFX_004, TriH004.sideMarkOK_F, TriH004.sideMarkOK_G, ⟨64, TriH004.bndOK_004⟩, Or.inr TriH004.marksG_004⟩
theorem one_s4 : SmallIdExcl ℂ Recs.s4 := ready4.small data4 (by decide) (by decide)
theorem two_s4 : TwoLink 4 3 (srecLink Recs.s4) := ready4.laurent data4
#check one_s4
#print axioms one_s4
#check two_s4
#print axioms two_s4

private theorem data5 : CheckedMarks Recs.s5 TriDI005.cert :=
  ⟨TriH005.certWFX_005, TriH005.sideMarkOK_F, TriH005.sideMarkOK_G, ⟨64, TriH005.bndOK_005⟩, Or.inr TriH005.marksG_005⟩
theorem one_s5 : SmallIdExcl ℂ Recs.s5 := ready5.small data5 (by decide) (by decide)
theorem two_s5 : TwoLink 4 3 (srecLink Recs.s5) := ready5.laurent data5
#check one_s5
#print axioms one_s5
#check two_s5
#print axioms two_s5

private theorem data6 : CheckedMarks Recs.s6 TriDI006.cert :=
  ⟨TriH006.certWFX_006, TriH006.sideMarkOK_F, TriH006.sideMarkOK_G, ⟨64, TriH006.bndOK_006⟩, Or.inr TriH006.marksG_006⟩
theorem one_s6 : SmallIdExcl ℂ Recs.s6 := ready6.small data6 (by decide) (by decide)
theorem two_s6 : TwoLink 4 3 (srecLink Recs.s6) := ready6.laurent data6
#check one_s6
#print axioms one_s6
#check two_s6
#print axioms two_s6

private theorem data7 : CheckedMarks Recs.s7 TriDI007.cert :=
  ⟨TriH007.certWFX_007, TriH007.sideMarkOK_F, TriH007.sideMarkOK_G, ⟨64, TriH007.bndOK_007⟩, Or.inr TriH007.marksG_007⟩
theorem one_s7 : SmallIdExcl ℂ Recs.s7 := ready7.small data7 (by decide) (by decide)
theorem two_s7 : TwoLink 4 3 (srecLink Recs.s7) := ready7.laurent data7
#check one_s7
#print axioms one_s7
#check two_s7
#print axioms two_s7

private theorem data8 : CheckedMarks Recs.s8 TriDI008.cert :=
  ⟨TriH008.certWFX_008, TriH008.sideMarkOK_F, TriH008.sideMarkOK_G, ⟨64, TriH008.bndOK_008⟩, Or.inr TriH008.marksG_008⟩
theorem one_s8 : SmallIdExcl ℂ Recs.s8 := ready8.small data8 (by decide) (by decide)
theorem two_s8 : TwoLink 4 3 (srecLink Recs.s8) := ready8.laurent data8
#check one_s8
#print axioms one_s8
#check two_s8
#print axioms two_s8

private theorem data9 : CheckedMarks Recs.s9 TriDI009.cert :=
  ⟨TriH009.certWFX_009, TriH009.sideMarkOK_F, TriH009.sideMarkOK_G, ⟨64, TriH009.bndOK_009⟩, Or.inr TriH009.marksG_009⟩
theorem one_s9 : SmallIdExcl ℂ Recs.s9 := ready9.small data9 (by decide) (by decide)
theorem two_s9 : TwoLink 4 3 (srecLink Recs.s9) := ready9.laurent data9
#check one_s9
#print axioms one_s9
#check two_s9
#print axioms two_s9

private theorem data10 : CheckedMarks Recs.s10 TriDI010.cert :=
  ⟨TriH010.certWFX_010, TriH010.sideMarkOK_F, TriH010.sideMarkOK_G, ⟨64, TriH010.bndOK_010⟩, Or.inr TriH010.marksG_010⟩
theorem one_s10 : SmallIdExcl ℂ Recs.s10 := ready10.small data10 (by decide) (by decide)
theorem two_s10 : TwoLink 4 3 (srecLink Recs.s10) := ready10.laurent data10
#check one_s10
#print axioms one_s10
#check two_s10
#print axioms two_s10

private theorem data11 : CheckedMarks Recs.s11 TriDI011.cert :=
  ⟨TriH011.certWFX_011, TriH011.sideMarkOK_F, TriH011.sideMarkOK_G, ⟨64, TriH011.bndOK_011⟩, Or.inr TriH011.marksG_011⟩
theorem one_s11 : SmallIdExcl ℂ Recs.s11 := ready11.small data11 (by decide) (by decide)
theorem two_s11 : TwoLink 4 3 (srecLink Recs.s11) := ready11.laurent data11
#check one_s11
#print axioms one_s11
#check two_s11
#print axioms two_s11

private theorem data12 : CheckedMarks Recs.s12 TriDI012.cert :=
  ⟨TriH012.certWFX_012, TriH012.sideMarkOK_F, TriH012.sideMarkOK_G, ⟨64, TriH012.bndOK_012⟩, Or.inr TriH012.marksG_012⟩
theorem one_s12 : SmallIdExcl ℂ Recs.s12 := ready12.small data12 (by decide) (by decide)
theorem two_s12 : TwoLink 4 3 (srecLink Recs.s12) := ready12.laurent data12
#check one_s12
#print axioms one_s12
#check two_s12
#print axioms two_s12

private theorem data13 : CheckedMarks Recs.s13 TriDI013.cert :=
  ⟨TriH013.certWFX_013, TriH013.sideMarkOK_F, TriH013.sideMarkOK_G, ⟨64, TriH013.bndOK_013⟩, Or.inl TriH013.marksG_013⟩
theorem one_s13 : SmallIdExcl ℂ Recs.s13 := ready13.small data13 (by decide) (by decide)
theorem two_s13 : TwoLink 5 3 (srecLink Recs.s13) := ready13.laurent data13
#check one_s13
#print axioms one_s13
#check two_s13
#print axioms two_s13

private theorem data14 : CheckedMarks Recs.s14 TriDI014.cert :=
  ⟨TriH014.certWFX_014, TriH014.sideMarkOK_F, TriH014.sideMarkOK_G, ⟨64, TriH014.bndOK_014⟩, Or.inl TriH014.marksG_014⟩
theorem one_s14 : SmallIdExcl ℂ Recs.s14 := ready14.small data14 (by decide) (by decide)
theorem two_s14 : TwoLink 5 3 (srecLink Recs.s14) := ready14.laurent data14
#check one_s14
#print axioms one_s14
#check two_s14
#print axioms two_s14

private theorem data15 : CheckedMarks Recs.s15 TriDI015.cert :=
  ⟨TriH015.certWFX_015, TriH015.sideMarkOK_F, TriH015.sideMarkOK_G, ⟨64, TriH015.bndOK_015⟩, Or.inl TriH015.marksG_015⟩
theorem one_s15 : SmallIdExcl ℂ Recs.s15 := ready15.small data15 (by decide) (by decide)
theorem two_s15 : TwoLink 5 3 (srecLink Recs.s15) := ready15.laurent data15
#check one_s15
#print axioms one_s15
#check two_s15
#print axioms two_s15

private theorem data16 : CheckedMarks Recs.s16 TriDI016.cert :=
  ⟨TriH016.certWFX_016, TriH016.sideMarkOK_F, TriH016.sideMarkOK_G, ⟨64, TriH016.bndOK_016⟩, Or.inl TriH016.marksG_016⟩
theorem one_s16 : SmallIdExcl ℂ Recs.s16 := ready16.small data16 (by decide) (by decide)
theorem two_s16 : TwoLink 5 3 (srecLink Recs.s16) := ready16.laurent data16
#check one_s16
#print axioms one_s16
#check two_s16
#print axioms two_s16

private theorem data17 : CheckedMarks Recs.s17 TriDI017.cert :=
  ⟨TriH017.certWFX_017, TriH017.sideMarkOK_F, TriH017.sideMarkOK_G, ⟨64, TriH017.bndOK_017⟩, Or.inr TriH017.marksG_017⟩
theorem one_s17 : SmallIdExcl ℂ Recs.s17 := ready17.small data17 (by decide) (by decide)
theorem two_s17 : TwoLink 5 3 (srecLink Recs.s17) := ready17.laurent data17
#check one_s17
#print axioms one_s17
#check two_s17
#print axioms two_s17

private theorem data18 : CheckedMarks Recs.s18 TriDI018.cert :=
  ⟨TriH018.certWFX_018, TriH018.sideMarkOK_F, TriH018.sideMarkOK_G, ⟨64, TriH018.bndOK_018⟩, Or.inr TriH018.marksG_018⟩
theorem one_s18 : SmallIdExcl ℂ Recs.s18 := ready18.small data18 (by decide) (by decide)
theorem two_s18 : TwoLink 5 3 (srecLink Recs.s18) := ready18.laurent data18
#check one_s18
#print axioms one_s18
#check two_s18
#print axioms two_s18

private theorem data19 : CheckedMarks Recs.s19 TriDI019.cert :=
  ⟨TriH019.certWFX_019, TriH019.sideMarkOK_F, TriH019.sideMarkOK_G, ⟨64, TriH019.bndOK_019⟩, Or.inl TriH019.marksG_019⟩
theorem one_s19 : SmallIdExcl ℂ Recs.s19 := ready19.small data19 (by decide) (by decide)
theorem two_s19 : TwoLink 6 3 (srecLink Recs.s19) := ready19.laurent data19
#check one_s19
#print axioms one_s19
#check two_s19
#print axioms two_s19

private theorem data20 : CheckedMarks Recs.s20 TriDI020.cert :=
  ⟨TriH020.certWFX_020, TriH020.sideMarkOK_F, TriH020.sideMarkOK_G, ⟨64, TriH020.bndOK_020⟩, Or.inl TriH020.marksG_020⟩
theorem one_s20 : SmallIdExcl ℂ Recs.s20 := ready20.small data20 (by decide) (by decide)
theorem two_s20 : TwoLink 6 3 (srecLink Recs.s20) := ready20.laurent data20
#check one_s20
#print axioms one_s20
#check two_s20
#print axioms two_s20

private theorem data21 : CheckedMarks Recs.s21 TriDI021.cert :=
  ⟨TriH021.certWFX_021, TriH021.sideMarkOK_F, TriH021.sideMarkOK_G, ⟨64, TriH021.bndOK_021⟩, Or.inl TriH021.marksG_021⟩
theorem one_s21 : SmallIdExcl ℂ Recs.s21 := ready21.small data21 (by decide) (by decide)
theorem two_s21 : TwoLink 6 3 (srecLink Recs.s21) := ready21.laurent data21
#check one_s21
#print axioms one_s21
#check two_s21
#print axioms two_s21

private theorem data22 : CheckedMarks Recs.s22 TriDI022.cert :=
  ⟨TriH022.certWFX_022, TriH022.sideMarkOK_F, TriH022.sideMarkOK_G, ⟨64, TriH022.bndOK_022⟩, Or.inr TriH022.marksG_022⟩
theorem one_s22 : SmallIdExcl ℂ Recs.s22 := ready22.small data22 (by decide) (by decide)
theorem two_s22 : TwoLink 6 3 (srecLink Recs.s22) := ready22.laurent data22
#check one_s22
#print axioms one_s22
#check two_s22
#print axioms two_s22

private theorem data23 : CheckedMarks Recs.s23 TriDI023.cert :=
  ⟨TriH023.certWFX_023, TriH023.sideMarkOK_F, TriH023.sideMarkOK_G, ⟨64, TriH023.bndOK_023⟩, Or.inl TriH023.marksG_023⟩
theorem one_s23 : SmallIdExcl ℂ Recs.s23 := ready23.small data23 (by decide) (by decide)
theorem two_s23 : TwoLink 6 3 (srecLink Recs.s23) := ready23.laurent data23
#check one_s23
#print axioms one_s23
#check two_s23
#print axioms two_s23

private theorem data24 : CheckedMarks Recs.s24 TriDI024.cert :=
  ⟨TriH024.certWFX_024, TriH024.sideMarkOK_F, TriH024.sideMarkOK_G, ⟨64, TriH024.bndOK_024⟩, Or.inl TriH024.marksG_024⟩
theorem one_s24 : SmallIdExcl ℂ Recs.s24 := ready24.small data24 (by decide) (by decide)
theorem two_s24 : TwoLink 6 3 (srecLink Recs.s24) := ready24.laurent data24
#check one_s24
#print axioms one_s24
#check two_s24
#print axioms two_s24

private theorem data25 : CheckedMarks Recs.s25 TriDI025.cert :=
  ⟨TriH025.certWFX_025, TriH025.sideMarkOK_F, TriH025.sideMarkOK_G, ⟨64, TriH025.bndOK_025⟩, Or.inl TriH025.marksG_025⟩
theorem one_s25 : SmallIdExcl ℂ Recs.s25 := ready25.small data25 (by decide) (by decide)
theorem two_s25 : TwoLink 7 3 (srecLink Recs.s25) := ready25.laurent data25
#check one_s25
#print axioms one_s25
#check two_s25
#print axioms two_s25

private theorem data27 : CheckedMarks Recs.s27 TriDI027.cert :=
  ⟨TriH027.certWFX_027, TriH027.sideMarkOK_F, TriH027.sideMarkOK_G, ⟨64, TriH027.bndOK_027⟩, Or.inl TriH027.marksG_027⟩
theorem one_s27 : SmallIdExcl ℂ Recs.s27 := ready27.small data27 (by decide) (by decide)
theorem two_s27 : TwoLink 7 3 (srecLink Recs.s27) := ready27.laurent data27
#check one_s27
#print axioms one_s27
#check two_s27
#print axioms two_s27

private theorem data28 : CheckedMarks Recs.s28 TriDI028.cert :=
  ⟨TriH028.certWFX_028, TriH028.sideMarkOK_F, TriH028.sideMarkOK_G, ⟨64, TriH028.bndOK_028⟩, Or.inl TriH028.marksG_028⟩
theorem one_s28 : SmallIdExcl ℂ Recs.s28 := ready28.small data28 (by decide) (by decide)
theorem two_s28 : TwoLink 7 3 (srecLink Recs.s28) := ready28.laurent data28
#check one_s28
#print axioms one_s28
#check two_s28
#print axioms two_s28

private theorem data29 : CheckedMarks Recs.s29 TriDI029.cert :=
  ⟨TriH029.certWFX_029, TriH029.sideMarkOK_F, TriH029.sideMarkOK_G, ⟨64, TriH029.bndOK_029⟩, Or.inl TriH029.marksG_029⟩
theorem one_s29 : SmallIdExcl ℂ Recs.s29 := ready29.small data29 (by decide) (by decide)
theorem two_s29 : TwoLink 7 3 (srecLink Recs.s29) := ready29.laurent data29
#check one_s29
#print axioms one_s29
#check two_s29
#print axioms two_s29

private theorem data30 : CheckedMarks Recs.s30 TriDI030.cert :=
  ⟨TriH030.certWFX_030, TriH030.sideMarkOK_F, TriH030.sideMarkOK_G, ⟨64, TriH030.bndOK_030⟩, Or.inl TriH030.marksG_030⟩
theorem one_s30 : SmallIdExcl ℂ Recs.s30 := ready30.small data30 (by decide) (by decide)
theorem two_s30 : TwoLink 7 3 (srecLink Recs.s30) := ready30.laurent data30
#check one_s30
#print axioms one_s30
#check two_s30
#print axioms two_s30

private theorem data31 : CheckedMarks Recs.s31 TriDI031.cert :=
  ⟨TriH031.certWFX_031, TriH031.sideMarkOK_F, TriH031.sideMarkOK_G, ⟨64, TriH031.bndOK_031⟩, Or.inl TriH031.marksG_031⟩
theorem one_s31 : SmallIdExcl ℂ Recs.s31 := ready31.small data31 (by decide) (by decide)
theorem two_s31 : TwoLink 7 3 (srecLink Recs.s31) := ready31.laurent data31
#check one_s31
#print axioms one_s31
#check two_s31
#print axioms two_s31

private theorem data32 : CheckedMarks Recs.s32 TriDI032.cert :=
  ⟨TriH032.certWFX_032, TriH032.sideMarkOK_F, TriH032.sideMarkOK_G, ⟨64, TriH032.bndOK_032⟩, Or.inl TriH032.marksG_032⟩
theorem one_s32 : SmallIdExcl ℂ Recs.s32 := ready32.small data32 (by decide) (by decide)
theorem two_s32 : TwoLink 7 3 (srecLink Recs.s32) := ready32.laurent data32
#check one_s32
#print axioms one_s32
#check two_s32
#print axioms two_s32

private theorem data33 : CheckedMarks Recs.s33 TriDI033.cert :=
  ⟨TriH033.certWFX_033, TriH033.sideMarkOK_F, TriH033.sideMarkOK_G, ⟨64, TriH033.bndOK_033⟩, Or.inl TriH033.marksG_033⟩
theorem one_s33 : SmallIdExcl ℂ Recs.s33 := ready33.small data33 (by decide) (by decide)
theorem two_s33 : TwoLink 7 3 (srecLink Recs.s33) := ready33.laurent data33
#check one_s33
#print axioms one_s33
#check two_s33
#print axioms two_s33

private theorem data34 : CheckedMarks Recs.s34 TriDI034.cert :=
  ⟨TriH034.certWFX_034, TriH034.sideMarkOK_F, TriH034.sideMarkOK_G, ⟨64, TriH034.bndOK_034⟩, Or.inl TriH034.marksG_034⟩
theorem one_s34 : SmallIdExcl ℂ Recs.s34 := ready34.small data34 (by decide) (by decide)
theorem two_s34 : TwoLink 7 3 (srecLink Recs.s34) := ready34.laurent data34
#check one_s34
#print axioms one_s34
#check two_s34
#print axioms two_s34

private theorem data35 : CheckedMarks Recs.s35 TriDI035.cert :=
  ⟨TriH035.certWFX_035, TriH035.sideMarkOK_F, TriH035.sideMarkOK_G, ⟨64, TriH035.bndOK_035⟩, Or.inl TriH035.marksG_035⟩
theorem one_s35 : SmallIdExcl ℂ Recs.s35 := ready35.small data35 (by decide) (by decide)
theorem two_s35 : TwoLink 7 3 (srecLink Recs.s35) := ready35.laurent data35
#check one_s35
#print axioms one_s35
#check two_s35
#print axioms two_s35

private theorem data36 : CheckedMarks Recs.s36 TriDI036.cert :=
  ⟨TriH036.certWFX_036, TriH036.sideMarkOK_F, TriH036.sideMarkOK_G, ⟨64, TriH036.bndOK_036⟩, Or.inl TriH036.marksG_036⟩
theorem one_s36 : SmallIdExcl ℂ Recs.s36 := ready36.small data36 (by decide) (by decide)
theorem two_s36 : TwoLink 7 3 (srecLink Recs.s36) := ready36.laurent data36
#check one_s36
#print axioms one_s36
#check two_s36
#print axioms two_s36

private theorem data37 : CheckedMarks Recs.s37 TriDI037.cert :=
  ⟨TriH037.certWFX_037, TriH037.sideMarkOK_F, TriH037.sideMarkOK_G, ⟨64, TriH037.bndOK_037⟩, Or.inl TriH037.marksG_037⟩
theorem one_s37 : SmallIdExcl ℂ Recs.s37 := ready37.small data37 (by decide) (by decide)
theorem two_s37 : TwoLink 7 3 (srecLink Recs.s37) := ready37.laurent data37
#check one_s37
#print axioms one_s37
#check two_s37
#print axioms two_s37

private theorem data38 : CheckedMarks Recs.s38 TriDI038.cert :=
  ⟨TriH038.certWFX_038, TriH038.sideMarkOK_F, TriH038.sideMarkOK_G, ⟨64, TriH038.bndOK_038⟩, Or.inl TriH038.marksG_038⟩
theorem one_s38 : SmallIdExcl ℂ Recs.s38 := ready38.small data38 (by decide) (by decide)
theorem two_s38 : TwoLink 7 3 (srecLink Recs.s38) := ready38.laurent data38
#check one_s38
#print axioms one_s38
#check two_s38
#print axioms two_s38

private theorem data39 : CheckedMarks Recs.s39 TriDI039.cert :=
  ⟨TriH039.certWFX_039, TriH039.sideMarkOK_F, TriH039.sideMarkOK_G, ⟨64, TriH039.bndOK_039⟩, Or.inl TriH039.marksG_039⟩
theorem one_s39 : SmallIdExcl ℂ Recs.s39 := ready39.small data39 (by decide) (by decide)
theorem two_s39 : TwoLink 7 3 (srecLink Recs.s39) := ready39.laurent data39
#check one_s39
#print axioms one_s39
#check two_s39
#print axioms two_s39

private theorem data40 : CheckedMarks Recs.s40 TriDI040.cert :=
  ⟨TriH040.certWFX_040, TriH040.sideMarkOK_F, TriH040.sideMarkOK_G, ⟨64, TriH040.bndOK_040⟩, Or.inl TriH040.marksG_040⟩
theorem one_s40 : SmallIdExcl ℂ Recs.s40 := ready40.small data40 (by decide) (by decide)
theorem two_s40 : TwoLink 7 3 (srecLink Recs.s40) := ready40.laurent data40
#check one_s40
#print axioms one_s40
#check two_s40
#print axioms two_s40

private theorem data41 : CheckedMarks Recs.s41 TriDI041.cert :=
  ⟨TriH041.certWFX_041, TriH041.sideMarkOK_F, TriH041.sideMarkOK_G, ⟨64, TriH041.bndOK_041⟩, Or.inl TriH041.marksG_041⟩
theorem one_s41 : SmallIdExcl ℂ Recs.s41 := ready41.small data41 (by decide) (by decide)
theorem two_s41 : TwoLink 7 3 (srecLink Recs.s41) := ready41.laurent data41
#check one_s41
#print axioms one_s41
#check two_s41
#print axioms two_s41

private theorem data42 : CheckedMarks Recs.s42 TriDI042.cert :=
  ⟨TriH042.certWFX_042, TriH042.sideMarkOK_F, TriH042.sideMarkOK_G, ⟨64, TriH042.bndOK_042⟩, Or.inl TriH042.marksG_042⟩
theorem one_s42 : SmallIdExcl ℂ Recs.s42 := ready42.small data42 (by decide) (by decide)
theorem two_s42 : TwoLink 7 3 (srecLink Recs.s42) := ready42.laurent data42
#check one_s42
#print axioms one_s42
#check two_s42
#print axioms two_s42

private theorem data122 : CheckedMarks Recs.s122 TriDI122.cert :=
  ⟨TriH122.certWFX_122, TriH122.sideMarkOK_F, TriH122.sideMarkOK_G, ⟨64, TriH122.bndOK_122⟩, Or.inl TriH122.marksG_122⟩
theorem one_s122 : SmallIdExcl ℂ Recs.s122 := ready122.small data122 (by decide) (by decide)
theorem two_s122 : TwoLink 5 4 (srecLink Recs.s122) := ready122.laurent data122
#check one_s122
#print axioms one_s122
#check two_s122
#print axioms two_s122

private theorem data123 : CheckedMarks Recs.s123 TriDI123.cert :=
  ⟨TriH123.certWFX_123, TriH123.sideMarkOK_F, TriH123.sideMarkOK_G, ⟨64, TriH123.bndOK_123⟩, Or.inl TriH123.marksG_123⟩
theorem one_s123 : SmallIdExcl ℂ Recs.s123 := ready123.small data123 (by decide) (by decide)
theorem two_s123 : TwoLink 5 4 (srecLink Recs.s123) := ready123.laurent data123
#check one_s123
#print axioms one_s123
#check two_s123
#print axioms two_s123

private theorem data124 : CheckedMarks Recs.s124 TriDI124.cert :=
  ⟨TriH124.certWFX_124, TriH124.sideMarkOK_F, TriH124.sideMarkOK_G, ⟨64, TriH124.bndOK_124⟩, Or.inl TriH124.marksG_124⟩
theorem one_s124 : SmallIdExcl ℂ Recs.s124 := ready124.small data124 (by decide) (by decide)
theorem two_s124 : TwoLink 5 4 (srecLink Recs.s124) := ready124.laurent data124
#check one_s124
#print axioms one_s124
#check two_s124
#print axioms two_s124

private theorem data125 : CheckedMarks Recs.s125 TriDI125.cert :=
  ⟨TriH125.certWFX_125, TriH125.sideMarkOK_F, TriH125.sideMarkOK_G, ⟨64, TriH125.bndOK_125⟩, Or.inl TriH125.marksG_125⟩
theorem one_s125 : SmallIdExcl ℂ Recs.s125 := ready125.small data125 (by decide) (by decide)
theorem two_s125 : TwoLink 5 4 (srecLink Recs.s125) := ready125.laurent data125
#check one_s125
#print axioms one_s125
#check two_s125
#print axioms two_s125
theorem links43 : Links_4_3 where
  one_s0 := one_s0
  two_s0 := two_s0
  one_s1 := one_s1
  two_s1 := two_s1
  one_s2 := one_s2
  two_s2 := two_s2
  one_s3 := one_s3
  two_s3 := two_s3
  one_s4 := one_s4
  two_s4 := two_s4
  one_s5 := one_s5
  two_s5 := two_s5
  one_s6 := one_s6
  two_s6 := two_s6
  one_s7 := one_s7
  two_s7 := two_s7
  one_s8 := one_s8
  two_s8 := two_s8
  one_s9 := one_s9
  two_s9 := two_s9
  one_s10 := one_s10
  two_s10 := two_s10
  one_s11 := one_s11
  two_s11 := two_s11
  one_s12 := one_s12
  two_s12 := two_s12
#check links43
#print axioms links43
theorem links53 : Links_5_3 where
  one_s13 := one_s13
  two_s13 := two_s13
  one_s14 := one_s14
  two_s14 := two_s14
  one_s15 := one_s15
  two_s15 := two_s15
  one_s16 := one_s16
  two_s16 := two_s16
  one_s17 := one_s17
  two_s17 := two_s17
  one_s18 := one_s18
  two_s18 := two_s18
#check links53
#print axioms links53
theorem links54 : Links_5_4 where
  one_s121 := one_s121
  two_s121 := two_s121
  one_s122 := one_s122
  two_s122 := two_s122
  one_s123 := one_s123
  two_s123 := two_s123
  one_s124 := one_s124
  two_s124 := two_s124
  one_s125 := one_s125
  two_s125 := two_s125
#check links54
#print axioms links54
theorem links63 : Links_6_3 where
  one_s19 := one_s19
  two_s19 := two_s19
  one_s20 := one_s20
  two_s20 := two_s20
  one_s21 := one_s21
  two_s21 := two_s21
  one_s22 := one_s22
  two_s22 := two_s22
  one_s23 := one_s23
  two_s23 := two_s23
  one_s24 := one_s24
  two_s24 := two_s24
#check links63
#print axioms links63
theorem links73 : Links_7_3 where
  one_s25 := one_s25
  two_s25 := two_s25
  one_s26 := one_s26
  two_s26 := two_s26
  one_s27 := one_s27
  two_s27 := two_s27
  one_s28 := one_s28
  two_s28 := two_s28
  one_s29 := one_s29
  two_s29 := two_s29
  one_s30 := one_s30
  two_s30 := two_s30
  one_s31 := one_s31
  two_s31 := two_s31
  one_s32 := one_s32
  two_s32 := two_s32
  one_s33 := one_s33
  two_s33 := two_s33
  one_s34 := one_s34
  two_s34 := two_s34
  one_s35 := one_s35
  two_s35 := two_s35
  one_s36 := one_s36
  two_s36 := two_s36
  one_s37 := one_s37
  two_s37 := two_s37
  one_s38 := one_s38
  two_s38 := two_s38
  one_s39 := one_s39
  two_s39 := two_s39
  one_s40 := one_s40
  two_s40 := two_s40
  one_s41 := one_s41
  two_s41 := two_s41
  one_s42 := one_s42
  two_s42 := two_s42
#check links73
#print axioms links73
end JSP773.TriLink
