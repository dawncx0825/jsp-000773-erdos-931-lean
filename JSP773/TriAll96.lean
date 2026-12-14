import JSP773.TriReal
import JSP773.TriLink96
import JSP773.Cert.TriH043
import JSP773.Cert.TriH044
import JSP773.Cert.TriH045
import JSP773.Cert.TriH046
import JSP773.Cert.TriH047
import JSP773.Cert.TriH048
import JSP773.Cert.TriH049
import JSP773.Cert.TriH050
import JSP773.Cert.TriH051
import JSP773.Cert.TriH052
import JSP773.Cert.TriH053
import JSP773.Cert.TriH054
import JSP773.Cert.TriH055
import JSP773.Cert.TriH056
import JSP773.Cert.TriH057
import JSP773.Cert.TriH058
import JSP773.Cert.TriH059
import JSP773.Cert.TriH060
import JSP773.Cert.TriH061
import JSP773.Cert.TriH062
import JSP773.Cert.TriH063
import JSP773.Cert.TriH064
import JSP773.Cert.TriH065
import JSP773.Cert.TriH066
import JSP773.Cert.TriH067
import JSP773.Cert.TriH068
import JSP773.Cert.TriH069
import JSP773.Cert.TriH070
import JSP773.Cert.TriH071
import JSP773.Cert.TriH072
import JSP773.Cert.TriH073
import JSP773.Cert.TriH074
import JSP773.Cert.TriH075
import JSP773.Cert.TriH076
import JSP773.Cert.TriH077
import JSP773.Cert.TriH078
import JSP773.Cert.TriH079
import JSP773.Cert.TriH080
import JSP773.Cert.TriH081
import JSP773.Cert.TriH082
import JSP773.Cert.TriH083
import JSP773.Cert.TriH084
import JSP773.Cert.TriH085
import JSP773.Cert.TriH086
import JSP773.Cert.TriH087
import JSP773.Cert.TriH088
import JSP773.Cert.TriH089
import JSP773.Cert.TriH090
import JSP773.Cert.TriH091
import JSP773.Cert.TriH092
import JSP773.Cert.TriH093
import JSP773.Cert.TriH094
import JSP773.Cert.TriH095
import JSP773.Cert.TriH096
import JSP773.Cert.TriH097
import JSP773.Cert.TriH098
import JSP773.Cert.TriH099
import JSP773.Cert.TriH100
import JSP773.Cert.TriH101
import JSP773.Cert.TriH102
import JSP773.Cert.TriH103
import JSP773.Cert.TriH104
import JSP773.Cert.TriH105
import JSP773.Cert.TriH106
import JSP773.Cert.TriH107
import JSP773.Cert.TriH108
import JSP773.Cert.TriH109
import JSP773.Cert.TriH110
import JSP773.Cert.TriH111
import JSP773.Cert.TriH112
import JSP773.Cert.TriH113
import JSP773.Cert.TriH114
import JSP773.Cert.TriH115
import JSP773.Cert.TriH116
import JSP773.Cert.TriH117
import JSP773.Cert.TriH118
import JSP773.Cert.TriH119
import JSP773.Cert.TriH120
import JSP773.Cert.TriH126
import JSP773.Cert.TriH127
import JSP773.Cert.TriH128
import JSP773.Cert.TriH129
import JSP773.Cert.TriH130
import JSP773.Cert.TriH131
import JSP773.Cert.TriH132
import JSP773.Cert.TriH133
import JSP773.Cert.TriH134
import JSP773.Cert.TriH135
import JSP773.Cert.TriH136
import JSP773.Cert.TriH137
import JSP773.Cert.TriH138
import JSP773.Cert.TriH139
import JSP773.Cert.TriH140
import JSP773.Cert.TriH141
import JSP773.Cert.TriH142
import JSP773.Cert.TriH143

namespace JSP773.TriLink
open JSP773.DChain JSP773.Cert JSP773.DFiniteSlope

private theorem data43 : CheckedMarks Recs.s43 TriDI043.cert :=
  ⟨TriH043.certWFX_043, TriH043.sideMarkOK_F, TriH043.sideMarkOK_G, ⟨64, TriH043.bndOK_043⟩, Or.inl TriH043.marksG_043⟩
theorem one_s43 : SmallIdExcl ℂ Recs.s43 := ready43.small data43 (by decide) (by decide)
theorem two_s43 : TwoLink 8 3 (srecLink Recs.s43) := ready43.laurent data43
#check one_s43
#print axioms one_s43
#check two_s43
#print axioms two_s43

private theorem data44 : CheckedMarks Recs.s44 TriDI044.cert :=
  ⟨TriH044.certWFX_044, TriH044.sideMarkOK_F, TriH044.sideMarkOK_G, ⟨64, TriH044.bndOK_044⟩, Or.inl TriH044.marksG_044⟩
theorem one_s44 : SmallIdExcl ℂ Recs.s44 := ready44.small data44 (by decide) (by decide)
theorem two_s44 : TwoLink 8 3 (srecLink Recs.s44) := ready44.laurent data44
#check one_s44
#print axioms one_s44
#check two_s44
#print axioms two_s44

private theorem data45 : CheckedMarks Recs.s45 TriDI045.cert :=
  ⟨TriH045.certWFX_045, TriH045.sideMarkOK_F, TriH045.sideMarkOK_G, ⟨64, TriH045.bndOK_045⟩, Or.inl TriH045.marksG_045⟩
theorem one_s45 : SmallIdExcl ℂ Recs.s45 := ready45.small data45 (by decide) (by decide)
theorem two_s45 : TwoLink 8 3 (srecLink Recs.s45) := ready45.laurent data45
#check one_s45
#print axioms one_s45
#check two_s45
#print axioms two_s45

private theorem data46 : CheckedMarks Recs.s46 TriDI046.cert :=
  ⟨TriH046.certWFX_046, TriH046.sideMarkOK_F, TriH046.sideMarkOK_G, ⟨64, TriH046.bndOK_046⟩, Or.inl TriH046.marksG_046⟩
theorem one_s46 : SmallIdExcl ℂ Recs.s46 := ready46.small data46 (by decide) (by decide)
theorem two_s46 : TwoLink 8 3 (srecLink Recs.s46) := ready46.laurent data46
#check one_s46
#print axioms one_s46
#check two_s46
#print axioms two_s46

private theorem data47 : CheckedMarks Recs.s47 TriDI047.cert :=
  ⟨TriH047.certWFX_047, TriH047.sideMarkOK_F, TriH047.sideMarkOK_G, ⟨64, TriH047.bndOK_047⟩, Or.inl TriH047.marksG_047⟩
theorem one_s47 : SmallIdExcl ℂ Recs.s47 := ready47.small data47 (by decide) (by decide)
theorem two_s47 : TwoLink 8 3 (srecLink Recs.s47) := ready47.laurent data47
#check one_s47
#print axioms one_s47
#check two_s47
#print axioms two_s47

private theorem data48 : CheckedMarks Recs.s48 TriDI048.cert :=
  ⟨TriH048.certWFX_048, TriH048.sideMarkOK_F, TriH048.sideMarkOK_G, ⟨64, TriH048.bndOK_048⟩, Or.inl TriH048.marksG_048⟩
theorem one_s48 : SmallIdExcl ℂ Recs.s48 := ready48.small data48 (by decide) (by decide)
theorem two_s48 : TwoLink 8 3 (srecLink Recs.s48) := ready48.laurent data48
#check one_s48
#print axioms one_s48
#check two_s48
#print axioms two_s48

private theorem data49 : CheckedMarks Recs.s49 TriDI049.cert :=
  ⟨TriH049.certWFX_049, TriH049.sideMarkOK_F, TriH049.sideMarkOK_G, ⟨64, TriH049.bndOK_049⟩, Or.inl TriH049.marksG_049⟩
theorem one_s49 : SmallIdExcl ℂ Recs.s49 := ready49.small data49 (by decide) (by decide)
theorem two_s49 : TwoLink 8 3 (srecLink Recs.s49) := ready49.laurent data49
#check one_s49
#print axioms one_s49
#check two_s49
#print axioms two_s49

private theorem data50 : CheckedMarks Recs.s50 TriDI050.cert :=
  ⟨TriH050.certWFX_050, TriH050.sideMarkOK_F, TriH050.sideMarkOK_G, ⟨64, TriH050.bndOK_050⟩, Or.inl TriH050.marksG_050⟩
theorem one_s50 : SmallIdExcl ℂ Recs.s50 := ready50.small data50 (by decide) (by decide)
theorem two_s50 : TwoLink 8 3 (srecLink Recs.s50) := ready50.laurent data50
#check one_s50
#print axioms one_s50
#check two_s50
#print axioms two_s50

private theorem data51 : CheckedMarks Recs.s51 TriDI051.cert :=
  ⟨TriH051.certWFX_051, TriH051.sideMarkOK_F, TriH051.sideMarkOK_G, ⟨64, TriH051.bndOK_051⟩, Or.inl TriH051.marksG_051⟩
theorem one_s51 : SmallIdExcl ℂ Recs.s51 := ready51.small data51 (by decide) (by decide)
theorem two_s51 : TwoLink 8 3 (srecLink Recs.s51) := ready51.laurent data51
#check one_s51
#print axioms one_s51
#check two_s51
#print axioms two_s51

private theorem data52 : CheckedMarks Recs.s52 TriDI052.cert :=
  ⟨TriH052.certWFX_052, TriH052.sideMarkOK_F, TriH052.sideMarkOK_G, ⟨64, TriH052.bndOK_052⟩, Or.inl TriH052.marksG_052⟩
theorem one_s52 : SmallIdExcl ℂ Recs.s52 := ready52.small data52 (by decide) (by decide)
theorem two_s52 : TwoLink 8 3 (srecLink Recs.s52) := ready52.laurent data52
#check one_s52
#print axioms one_s52
#check two_s52
#print axioms two_s52

private theorem data53 : CheckedMarks Recs.s53 TriDI053.cert :=
  ⟨TriH053.certWFX_053, TriH053.sideMarkOK_F, TriH053.sideMarkOK_G, ⟨64, TriH053.bndOK_053⟩, Or.inl TriH053.marksG_053⟩
theorem one_s53 : SmallIdExcl ℂ Recs.s53 := ready53.small data53 (by decide) (by decide)
theorem two_s53 : TwoLink 8 3 (srecLink Recs.s53) := ready53.laurent data53
#check one_s53
#print axioms one_s53
#check two_s53
#print axioms two_s53

private theorem data54 : CheckedMarks Recs.s54 TriDI054.cert :=
  ⟨TriH054.certWFX_054, TriH054.sideMarkOK_F, TriH054.sideMarkOK_G, ⟨64, TriH054.bndOK_054⟩, Or.inl TriH054.marksG_054⟩
theorem one_s54 : SmallIdExcl ℂ Recs.s54 := ready54.small data54 (by decide) (by decide)
theorem two_s54 : TwoLink 8 3 (srecLink Recs.s54) := ready54.laurent data54
#check one_s54
#print axioms one_s54
#check two_s54
#print axioms two_s54

private theorem data55 : CheckedMarks Recs.s55 TriDI055.cert :=
  ⟨TriH055.certWFX_055, TriH055.sideMarkOK_F, TriH055.sideMarkOK_G, ⟨64, TriH055.bndOK_055⟩, Or.inl TriH055.marksG_055⟩
theorem one_s55 : SmallIdExcl ℂ Recs.s55 := ready55.small data55 (by decide) (by decide)
theorem two_s55 : TwoLink 8 3 (srecLink Recs.s55) := ready55.laurent data55
#check one_s55
#print axioms one_s55
#check two_s55
#print axioms two_s55

private theorem data56 : CheckedMarks Recs.s56 TriDI056.cert :=
  ⟨TriH056.certWFX_056, TriH056.sideMarkOK_F, TriH056.sideMarkOK_G, ⟨64, TriH056.bndOK_056⟩, Or.inl TriH056.marksG_056⟩
theorem one_s56 : SmallIdExcl ℂ Recs.s56 := ready56.small data56 (by decide) (by decide)
theorem two_s56 : TwoLink 8 3 (srecLink Recs.s56) := ready56.laurent data56
#check one_s56
#print axioms one_s56
#check two_s56
#print axioms two_s56

private theorem data57 : CheckedMarks Recs.s57 TriDI057.cert :=
  ⟨TriH057.certWFX_057, TriH057.sideMarkOK_F, TriH057.sideMarkOK_G, ⟨64, TriH057.bndOK_057⟩, Or.inl TriH057.marksG_057⟩
theorem one_s57 : SmallIdExcl ℂ Recs.s57 := ready57.small data57 (by decide) (by decide)
theorem two_s57 : TwoLink 8 3 (srecLink Recs.s57) := ready57.laurent data57
#check one_s57
#print axioms one_s57
#check two_s57
#print axioms two_s57

private theorem data58 : CheckedMarks Recs.s58 TriDI058.cert :=
  ⟨TriH058.certWFX_058, TriH058.sideMarkOK_F, TriH058.sideMarkOK_G, ⟨64, TriH058.bndOK_058⟩, Or.inl TriH058.marksG_058⟩
theorem one_s58 : SmallIdExcl ℂ Recs.s58 := ready58.small data58 (by decide) (by decide)
theorem two_s58 : TwoLink 8 3 (srecLink Recs.s58) := ready58.laurent data58
#check one_s58
#print axioms one_s58
#check two_s58
#print axioms two_s58

private theorem data59 : CheckedMarks Recs.s59 TriDI059.cert :=
  ⟨TriH059.certWFX_059, TriH059.sideMarkOK_F, TriH059.sideMarkOK_G, ⟨64, TriH059.bndOK_059⟩, Or.inl TriH059.marksG_059⟩
theorem one_s59 : SmallIdExcl ℂ Recs.s59 := ready59.small data59 (by decide) (by decide)
theorem two_s59 : TwoLink 8 3 (srecLink Recs.s59) := ready59.laurent data59
#check one_s59
#print axioms one_s59
#check two_s59
#print axioms two_s59

private theorem data60 : CheckedMarks Recs.s60 TriDI060.cert :=
  ⟨TriH060.certWFX_060, TriH060.sideMarkOK_F, TriH060.sideMarkOK_G, ⟨64, TriH060.bndOK_060⟩, Or.inl TriH060.marksG_060⟩
theorem one_s60 : SmallIdExcl ℂ Recs.s60 := ready60.small data60 (by decide) (by decide)
theorem two_s60 : TwoLink 9 3 (srecLink Recs.s60) := ready60.laurent data60
#check one_s60
#print axioms one_s60
#check two_s60
#print axioms two_s60

private theorem data61 : CheckedMarks Recs.s61 TriDI061.cert :=
  ⟨TriH061.certWFX_061, TriH061.sideMarkOK_F, TriH061.sideMarkOK_G, ⟨64, TriH061.bndOK_061⟩, Or.inl TriH061.marksG_061⟩
theorem one_s61 : SmallIdExcl ℂ Recs.s61 := ready61.small data61 (by decide) (by decide)
theorem two_s61 : TwoLink 9 3 (srecLink Recs.s61) := ready61.laurent data61
#check one_s61
#print axioms one_s61
#check two_s61
#print axioms two_s61

private theorem data62 : CheckedMarks Recs.s62 TriDI062.cert :=
  ⟨TriH062.certWFX_062, TriH062.sideMarkOK_F, TriH062.sideMarkOK_G, ⟨64, TriH062.bndOK_062⟩, Or.inl TriH062.marksG_062⟩
theorem one_s62 : SmallIdExcl ℂ Recs.s62 := ready62.small data62 (by decide) (by decide)
theorem two_s62 : TwoLink 9 3 (srecLink Recs.s62) := ready62.laurent data62
#check one_s62
#print axioms one_s62
#check two_s62
#print axioms two_s62

private theorem data63 : CheckedMarks Recs.s63 TriDI063.cert :=
  ⟨TriH063.certWFX_063, TriH063.sideMarkOK_F, TriH063.sideMarkOK_G, ⟨64, TriH063.bndOK_063⟩, Or.inl TriH063.marksG_063⟩
theorem one_s63 : SmallIdExcl ℂ Recs.s63 := ready63.small data63 (by decide) (by decide)
theorem two_s63 : TwoLink 9 3 (srecLink Recs.s63) := ready63.laurent data63
#check one_s63
#print axioms one_s63
#check two_s63
#print axioms two_s63

private theorem data64 : CheckedMarks Recs.s64 TriDI064.cert :=
  ⟨TriH064.certWFX_064, TriH064.sideMarkOK_F, TriH064.sideMarkOK_G, ⟨64, TriH064.bndOK_064⟩, Or.inl TriH064.marksG_064⟩
theorem one_s64 : SmallIdExcl ℂ Recs.s64 := ready64.small data64 (by decide) (by decide)
theorem two_s64 : TwoLink 9 3 (srecLink Recs.s64) := ready64.laurent data64
#check one_s64
#print axioms one_s64
#check two_s64
#print axioms two_s64

private theorem data65 : CheckedMarks Recs.s65 TriDI065.cert :=
  ⟨TriH065.certWFX_065, TriH065.sideMarkOK_F, TriH065.sideMarkOK_G, ⟨64, TriH065.bndOK_065⟩, Or.inl TriH065.marksG_065⟩
theorem one_s65 : SmallIdExcl ℂ Recs.s65 := ready65.small data65 (by decide) (by decide)
theorem two_s65 : TwoLink 9 3 (srecLink Recs.s65) := ready65.laurent data65
#check one_s65
#print axioms one_s65
#check two_s65
#print axioms two_s65

private theorem data66 : CheckedMarks Recs.s66 TriDI066.cert :=
  ⟨TriH066.certWFX_066, TriH066.sideMarkOK_F, TriH066.sideMarkOK_G, ⟨64, TriH066.bndOK_066⟩, Or.inl TriH066.marksG_066⟩
theorem one_s66 : SmallIdExcl ℂ Recs.s66 := ready66.small data66 (by decide) (by decide)
theorem two_s66 : TwoLink 9 3 (srecLink Recs.s66) := ready66.laurent data66
#check one_s66
#print axioms one_s66
#check two_s66
#print axioms two_s66

private theorem data67 : CheckedMarks Recs.s67 TriDI067.cert :=
  ⟨TriH067.certWFX_067, TriH067.sideMarkOK_F, TriH067.sideMarkOK_G, ⟨64, TriH067.bndOK_067⟩, Or.inl TriH067.marksG_067⟩
theorem one_s67 : SmallIdExcl ℂ Recs.s67 := ready67.small data67 (by decide) (by decide)
theorem two_s67 : TwoLink 9 3 (srecLink Recs.s67) := ready67.laurent data67
#check one_s67
#print axioms one_s67
#check two_s67
#print axioms two_s67

private theorem data68 : CheckedMarks Recs.s68 TriDI068.cert :=
  ⟨TriH068.certWFX_068, TriH068.sideMarkOK_F, TriH068.sideMarkOK_G, ⟨64, TriH068.bndOK_068⟩, Or.inl TriH068.marksG_068⟩
theorem one_s68 : SmallIdExcl ℂ Recs.s68 := ready68.small data68 (by decide) (by decide)
theorem two_s68 : TwoLink 9 3 (srecLink Recs.s68) := ready68.laurent data68
#check one_s68
#print axioms one_s68
#check two_s68
#print axioms two_s68

private theorem data69 : CheckedMarks Recs.s69 TriDI069.cert :=
  ⟨TriH069.certWFX_069, TriH069.sideMarkOK_F, TriH069.sideMarkOK_G, ⟨64, TriH069.bndOK_069⟩, Or.inl TriH069.marksG_069⟩
theorem one_s69 : SmallIdExcl ℂ Recs.s69 := ready69.small data69 (by decide) (by decide)
theorem two_s69 : TwoLink 9 3 (srecLink Recs.s69) := ready69.laurent data69
#check one_s69
#print axioms one_s69
#check two_s69
#print axioms two_s69

private theorem data70 : CheckedMarks Recs.s70 TriDI070.cert :=
  ⟨TriH070.certWFX_070, TriH070.sideMarkOK_F, TriH070.sideMarkOK_G, ⟨64, TriH070.bndOK_070⟩, Or.inl TriH070.marksG_070⟩
theorem one_s70 : SmallIdExcl ℂ Recs.s70 := ready70.small data70 (by decide) (by decide)
theorem two_s70 : TwoLink 10 3 (srecLink Recs.s70) := ready70.laurent data70
#check one_s70
#print axioms one_s70
#check two_s70
#print axioms two_s70

private theorem data71 : CheckedMarks Recs.s71 TriDI071.cert :=
  ⟨TriH071.certWFX_071, TriH071.sideMarkOK_F, TriH071.sideMarkOK_G, ⟨64, TriH071.bndOK_071⟩, Or.inl TriH071.marksG_071⟩
theorem one_s71 : SmallIdExcl ℂ Recs.s71 := ready71.small data71 (by decide) (by decide)
theorem two_s71 : TwoLink 10 3 (srecLink Recs.s71) := ready71.laurent data71
#check one_s71
#print axioms one_s71
#check two_s71
#print axioms two_s71

private theorem data72 : CheckedMarks Recs.s72 TriDI072.cert :=
  ⟨TriH072.certWFX_072, TriH072.sideMarkOK_F, TriH072.sideMarkOK_G, ⟨64, TriH072.bndOK_072⟩, Or.inl TriH072.marksG_072⟩
theorem one_s72 : SmallIdExcl ℂ Recs.s72 := ready72.small data72 (by decide) (by decide)
theorem two_s72 : TwoLink 10 3 (srecLink Recs.s72) := ready72.laurent data72
#check one_s72
#print axioms one_s72
#check two_s72
#print axioms two_s72

private theorem data73 : CheckedMarks Recs.s73 TriDI073.cert :=
  ⟨TriH073.certWFX_073, TriH073.sideMarkOK_F, TriH073.sideMarkOK_G, ⟨64, TriH073.bndOK_073⟩, Or.inl TriH073.marksG_073⟩
theorem one_s73 : SmallIdExcl ℂ Recs.s73 := ready73.small data73 (by decide) (by decide)
theorem two_s73 : TwoLink 10 3 (srecLink Recs.s73) := ready73.laurent data73
#check one_s73
#print axioms one_s73
#check two_s73
#print axioms two_s73

private theorem data74 : CheckedMarks Recs.s74 TriDI074.cert :=
  ⟨TriH074.certWFX_074, TriH074.sideMarkOK_F, TriH074.sideMarkOK_G, ⟨64, TriH074.bndOK_074⟩, Or.inl TriH074.marksG_074⟩
theorem one_s74 : SmallIdExcl ℂ Recs.s74 := ready74.small data74 (by decide) (by decide)
theorem two_s74 : TwoLink 10 3 (srecLink Recs.s74) := ready74.laurent data74
#check one_s74
#print axioms one_s74
#check two_s74
#print axioms two_s74

private theorem data75 : CheckedMarks Recs.s75 TriDI075.cert :=
  ⟨TriH075.certWFX_075, TriH075.sideMarkOK_F, TriH075.sideMarkOK_G, ⟨64, TriH075.bndOK_075⟩, Or.inl TriH075.marksG_075⟩
theorem one_s75 : SmallIdExcl ℂ Recs.s75 := ready75.small data75 (by decide) (by decide)
theorem two_s75 : TwoLink 10 3 (srecLink Recs.s75) := ready75.laurent data75
#check one_s75
#print axioms one_s75
#check two_s75
#print axioms two_s75

private theorem data76 : CheckedMarks Recs.s76 TriDI076.cert :=
  ⟨TriH076.certWFX_076, TriH076.sideMarkOK_F, TriH076.sideMarkOK_G, ⟨64, TriH076.bndOK_076⟩, Or.inl TriH076.marksG_076⟩
theorem one_s76 : SmallIdExcl ℂ Recs.s76 := ready76.small data76 (by decide) (by decide)
theorem two_s76 : TwoLink 10 3 (srecLink Recs.s76) := ready76.laurent data76
#check one_s76
#print axioms one_s76
#check two_s76
#print axioms two_s76

private theorem data77 : CheckedMarks Recs.s77 TriDI077.cert :=
  ⟨TriH077.certWFX_077, TriH077.sideMarkOK_F, TriH077.sideMarkOK_G, ⟨64, TriH077.bndOK_077⟩, Or.inl TriH077.marksG_077⟩
theorem one_s77 : SmallIdExcl ℂ Recs.s77 := ready77.small data77 (by decide) (by decide)
theorem two_s77 : TwoLink 10 3 (srecLink Recs.s77) := ready77.laurent data77
#check one_s77
#print axioms one_s77
#check two_s77
#print axioms two_s77

private theorem data78 : CheckedMarks Recs.s78 TriDI078.cert :=
  ⟨TriH078.certWFX_078, TriH078.sideMarkOK_F, TriH078.sideMarkOK_G, ⟨64, TriH078.bndOK_078⟩, Or.inl TriH078.marksG_078⟩
theorem one_s78 : SmallIdExcl ℂ Recs.s78 := ready78.small data78 (by decide) (by decide)
theorem two_s78 : TwoLink 10 3 (srecLink Recs.s78) := ready78.laurent data78
#check one_s78
#print axioms one_s78
#check two_s78
#print axioms two_s78

private theorem data79 : CheckedMarks Recs.s79 TriDI079.cert :=
  ⟨TriH079.certWFX_079, TriH079.sideMarkOK_F, TriH079.sideMarkOK_G, ⟨64, TriH079.bndOK_079⟩, Or.inl TriH079.marksG_079⟩
theorem one_s79 : SmallIdExcl ℂ Recs.s79 := ready79.small data79 (by decide) (by decide)
theorem two_s79 : TwoLink 10 3 (srecLink Recs.s79) := ready79.laurent data79
#check one_s79
#print axioms one_s79
#check two_s79
#print axioms two_s79

private theorem data80 : CheckedMarks Recs.s80 TriDI080.cert :=
  ⟨TriH080.certWFX_080, TriH080.sideMarkOK_F, TriH080.sideMarkOK_G, ⟨64, TriH080.bndOK_080⟩, Or.inl TriH080.marksG_080⟩
theorem one_s80 : SmallIdExcl ℂ Recs.s80 := ready80.small data80 (by decide) (by decide)
theorem two_s80 : TwoLink 10 3 (srecLink Recs.s80) := ready80.laurent data80
#check one_s80
#print axioms one_s80
#check two_s80
#print axioms two_s80

private theorem data81 : CheckedMarks Recs.s81 TriDI081.cert :=
  ⟨TriH081.certWFX_081, TriH081.sideMarkOK_F, TriH081.sideMarkOK_G, ⟨64, TriH081.bndOK_081⟩, Or.inl TriH081.marksG_081⟩
theorem one_s81 : SmallIdExcl ℂ Recs.s81 := ready81.small data81 (by decide) (by decide)
theorem two_s81 : TwoLink 10 3 (srecLink Recs.s81) := ready81.laurent data81
#check one_s81
#print axioms one_s81
#check two_s81
#print axioms two_s81

private theorem data82 : CheckedMarks Recs.s82 TriDI082.cert :=
  ⟨TriH082.certWFX_082, TriH082.sideMarkOK_F, TriH082.sideMarkOK_G, ⟨64, TriH082.bndOK_082⟩, Or.inl TriH082.marksG_082⟩
theorem one_s82 : SmallIdExcl ℂ Recs.s82 := ready82.small data82 (by decide) (by decide)
theorem two_s82 : TwoLink 10 3 (srecLink Recs.s82) := ready82.laurent data82
#check one_s82
#print axioms one_s82
#check two_s82
#print axioms two_s82

private theorem data83 : CheckedMarks Recs.s83 TriDI083.cert :=
  ⟨TriH083.certWFX_083, TriH083.sideMarkOK_F, TriH083.sideMarkOK_G, ⟨64, TriH083.bndOK_083⟩, Or.inl TriH083.marksG_083⟩
theorem one_s83 : SmallIdExcl ℂ Recs.s83 := ready83.small data83 (by decide) (by decide)
theorem two_s83 : TwoLink 10 3 (srecLink Recs.s83) := ready83.laurent data83
#check one_s83
#print axioms one_s83
#check two_s83
#print axioms two_s83

private theorem data84 : CheckedMarks Recs.s84 TriDI084.cert :=
  ⟨TriH084.certWFX_084, TriH084.sideMarkOK_F, TriH084.sideMarkOK_G, ⟨64, TriH084.bndOK_084⟩, Or.inl TriH084.marksG_084⟩
theorem one_s84 : SmallIdExcl ℂ Recs.s84 := ready84.small data84 (by decide) (by decide)
theorem two_s84 : TwoLink 10 3 (srecLink Recs.s84) := ready84.laurent data84
#check one_s84
#print axioms one_s84
#check two_s84
#print axioms two_s84

private theorem data85 : CheckedMarks Recs.s85 TriDI085.cert :=
  ⟨TriH085.certWFX_085, TriH085.sideMarkOK_F, TriH085.sideMarkOK_G, ⟨64, TriH085.bndOK_085⟩, Or.inl TriH085.marksG_085⟩
theorem one_s85 : SmallIdExcl ℂ Recs.s85 := ready85.small data85 (by decide) (by decide)
theorem two_s85 : TwoLink 11 3 (srecLink Recs.s85) := ready85.laurent data85
#check one_s85
#print axioms one_s85
#check two_s85
#print axioms two_s85

private theorem data86 : CheckedMarks Recs.s86 TriDI086.cert :=
  ⟨TriH086.certWFX_086, TriH086.sideMarkOK_F, TriH086.sideMarkOK_G, ⟨64, TriH086.bndOK_086⟩, Or.inl TriH086.marksG_086⟩
theorem one_s86 : SmallIdExcl ℂ Recs.s86 := ready86.small data86 (by decide) (by decide)
theorem two_s86 : TwoLink 11 3 (srecLink Recs.s86) := ready86.laurent data86
#check one_s86
#print axioms one_s86
#check two_s86
#print axioms two_s86

private theorem data87 : CheckedMarks Recs.s87 TriDI087.cert :=
  ⟨TriH087.certWFX_087, TriH087.sideMarkOK_F, TriH087.sideMarkOK_G, ⟨64, TriH087.bndOK_087⟩, Or.inl TriH087.marksG_087⟩
theorem one_s87 : SmallIdExcl ℂ Recs.s87 := ready87.small data87 (by decide) (by decide)
theorem two_s87 : TwoLink 11 3 (srecLink Recs.s87) := ready87.laurent data87
#check one_s87
#print axioms one_s87
#check two_s87
#print axioms two_s87

private theorem data88 : CheckedMarks Recs.s88 TriDI088.cert :=
  ⟨TriH088.certWFX_088, TriH088.sideMarkOK_F, TriH088.sideMarkOK_G, ⟨64, TriH088.bndOK_088⟩, Or.inl TriH088.marksG_088⟩
theorem one_s88 : SmallIdExcl ℂ Recs.s88 := ready88.small data88 (by decide) (by decide)
theorem two_s88 : TwoLink 11 3 (srecLink Recs.s88) := ready88.laurent data88
#check one_s88
#print axioms one_s88
#check two_s88
#print axioms two_s88

private theorem data89 : CheckedMarks Recs.s89 TriDI089.cert :=
  ⟨TriH089.certWFX_089, TriH089.sideMarkOK_F, TriH089.sideMarkOK_G, ⟨64, TriH089.bndOK_089⟩, Or.inl TriH089.marksG_089⟩
theorem one_s89 : SmallIdExcl ℂ Recs.s89 := ready89.small data89 (by decide) (by decide)
theorem two_s89 : TwoLink 11 3 (srecLink Recs.s89) := ready89.laurent data89
#check one_s89
#print axioms one_s89
#check two_s89
#print axioms two_s89

private theorem data90 : CheckedMarks Recs.s90 TriDI090.cert :=
  ⟨TriH090.certWFX_090, TriH090.sideMarkOK_F, TriH090.sideMarkOK_G, ⟨64, TriH090.bndOK_090⟩, Or.inl TriH090.marksG_090⟩
theorem one_s90 : SmallIdExcl ℂ Recs.s90 := ready90.small data90 (by decide) (by decide)
theorem two_s90 : TwoLink 11 3 (srecLink Recs.s90) := ready90.laurent data90
#check one_s90
#print axioms one_s90
#check two_s90
#print axioms two_s90

private theorem data91 : CheckedMarks Recs.s91 TriDI091.cert :=
  ⟨TriH091.certWFX_091, TriH091.sideMarkOK_F, TriH091.sideMarkOK_G, ⟨64, TriH091.bndOK_091⟩, Or.inl TriH091.marksG_091⟩
theorem one_s91 : SmallIdExcl ℂ Recs.s91 := ready91.small data91 (by decide) (by decide)
theorem two_s91 : TwoLink 11 3 (srecLink Recs.s91) := ready91.laurent data91
#check one_s91
#print axioms one_s91
#check two_s91
#print axioms two_s91

private theorem data92 : CheckedMarks Recs.s92 TriDI092.cert :=
  ⟨TriH092.certWFX_092, TriH092.sideMarkOK_F, TriH092.sideMarkOK_G, ⟨64, TriH092.bndOK_092⟩, Or.inl TriH092.marksG_092⟩
theorem one_s92 : SmallIdExcl ℂ Recs.s92 := ready92.small data92 (by decide) (by decide)
theorem two_s92 : TwoLink 11 3 (srecLink Recs.s92) := ready92.laurent data92
#check one_s92
#print axioms one_s92
#check two_s92
#print axioms two_s92

private theorem data93 : CheckedMarks Recs.s93 TriDI093.cert :=
  ⟨TriH093.certWFX_093, TriH093.sideMarkOK_F, TriH093.sideMarkOK_G, ⟨64, TriH093.bndOK_093⟩, Or.inl TriH093.marksG_093⟩
theorem one_s93 : SmallIdExcl ℂ Recs.s93 := ready93.small data93 (by decide) (by decide)
theorem two_s93 : TwoLink 11 3 (srecLink Recs.s93) := ready93.laurent data93
#check one_s93
#print axioms one_s93
#check two_s93
#print axioms two_s93

private theorem data94 : CheckedMarks Recs.s94 TriDI094.cert :=
  ⟨TriH094.certWFX_094, TriH094.sideMarkOK_F, TriH094.sideMarkOK_G, ⟨64, TriH094.bndOK_094⟩, Or.inl TriH094.marksG_094⟩
theorem one_s94 : SmallIdExcl ℂ Recs.s94 := ready94.small data94 (by decide) (by decide)
theorem two_s94 : TwoLink 11 3 (srecLink Recs.s94) := ready94.laurent data94
#check one_s94
#print axioms one_s94
#check two_s94
#print axioms two_s94

private theorem data95 : CheckedMarks Recs.s95 TriDI095.cert :=
  ⟨TriH095.certWFX_095, TriH095.sideMarkOK_F, TriH095.sideMarkOK_G, ⟨64, TriH095.bndOK_095⟩, Or.inl TriH095.marksG_095⟩
theorem one_s95 : SmallIdExcl ℂ Recs.s95 := ready95.small data95 (by decide) (by decide)
theorem two_s95 : TwoLink 11 3 (srecLink Recs.s95) := ready95.laurent data95
#check one_s95
#print axioms one_s95
#check two_s95
#print axioms two_s95

private theorem data96 : CheckedMarks Recs.s96 TriDI096.cert :=
  ⟨TriH096.certWFX_096, TriH096.sideMarkOK_F, TriH096.sideMarkOK_G, ⟨64, TriH096.bndOK_096⟩, Or.inl TriH096.marksG_096⟩
theorem one_s96 : SmallIdExcl ℂ Recs.s96 := ready96.small data96 (by decide) (by decide)
theorem two_s96 : TwoLink 11 3 (srecLink Recs.s96) := ready96.laurent data96
#check one_s96
#print axioms one_s96
#check two_s96
#print axioms two_s96

private theorem data97 : CheckedMarks Recs.s97 TriDI097.cert :=
  ⟨TriH097.certWFX_097, TriH097.sideMarkOK_F, TriH097.sideMarkOK_G, ⟨64, TriH097.bndOK_097⟩, Or.inl TriH097.marksG_097⟩
theorem one_s97 : SmallIdExcl ℂ Recs.s97 := ready97.small data97 (by decide) (by decide)
theorem two_s97 : TwoLink 11 3 (srecLink Recs.s97) := ready97.laurent data97
#check one_s97
#print axioms one_s97
#check two_s97
#print axioms two_s97

private theorem data98 : CheckedMarks Recs.s98 TriDI098.cert :=
  ⟨TriH098.certWFX_098, TriH098.sideMarkOK_F, TriH098.sideMarkOK_G, ⟨64, TriH098.bndOK_098⟩, Or.inl TriH098.marksG_098⟩
theorem one_s98 : SmallIdExcl ℂ Recs.s98 := ready98.small data98 (by decide) (by decide)
theorem two_s98 : TwoLink 11 3 (srecLink Recs.s98) := ready98.laurent data98
#check one_s98
#print axioms one_s98
#check two_s98
#print axioms two_s98

private theorem data99 : CheckedMarks Recs.s99 TriDI099.cert :=
  ⟨TriH099.certWFX_099, TriH099.sideMarkOK_F, TriH099.sideMarkOK_G, ⟨64, TriH099.bndOK_099⟩, Or.inl TriH099.marksG_099⟩
theorem one_s99 : SmallIdExcl ℂ Recs.s99 := ready99.small data99 (by decide) (by decide)
theorem two_s99 : TwoLink 12 3 (srecLink Recs.s99) := ready99.laurent data99
#check one_s99
#print axioms one_s99
#check two_s99
#print axioms two_s99

private theorem data100 : CheckedMarks Recs.s100 TriDI100.cert :=
  ⟨TriH100.certWFX_100, TriH100.sideMarkOK_F, TriH100.sideMarkOK_G, ⟨64, TriH100.bndOK_100⟩, Or.inl TriH100.marksG_100⟩
theorem one_s100 : SmallIdExcl ℂ Recs.s100 := ready100.small data100 (by decide) (by decide)
theorem two_s100 : TwoLink 12 3 (srecLink Recs.s100) := ready100.laurent data100
#check one_s100
#print axioms one_s100
#check two_s100
#print axioms two_s100

private theorem data101 : CheckedMarks Recs.s101 TriDI101.cert :=
  ⟨TriH101.certWFX_101, TriH101.sideMarkOK_F, TriH101.sideMarkOK_G, ⟨64, TriH101.bndOK_101⟩, Or.inl TriH101.marksG_101⟩
theorem one_s101 : SmallIdExcl ℂ Recs.s101 := ready101.small data101 (by decide) (by decide)
theorem two_s101 : TwoLink 12 3 (srecLink Recs.s101) := ready101.laurent data101
#check one_s101
#print axioms one_s101
#check two_s101
#print axioms two_s101

private theorem data102 : CheckedMarks Recs.s102 TriDI102.cert :=
  ⟨TriH102.certWFX_102, TriH102.sideMarkOK_F, TriH102.sideMarkOK_G, ⟨64, TriH102.bndOK_102⟩, Or.inl TriH102.marksG_102⟩
theorem one_s102 : SmallIdExcl ℂ Recs.s102 := ready102.small data102 (by decide) (by decide)
theorem two_s102 : TwoLink 12 3 (srecLink Recs.s102) := ready102.laurent data102
#check one_s102
#print axioms one_s102
#check two_s102
#print axioms two_s102

private theorem data103 : CheckedMarks Recs.s103 TriDI103.cert :=
  ⟨TriH103.certWFX_103, TriH103.sideMarkOK_F, TriH103.sideMarkOK_G, ⟨64, TriH103.bndOK_103⟩, Or.inl TriH103.marksG_103⟩
theorem one_s103 : SmallIdExcl ℂ Recs.s103 := ready103.small data103 (by decide) (by decide)
theorem two_s103 : TwoLink 13 3 (srecLink Recs.s103) := ready103.laurent data103
#check one_s103
#print axioms one_s103
#check two_s103
#print axioms two_s103

private theorem data104 : CheckedMarks Recs.s104 TriDI104.cert :=
  ⟨TriH104.certWFX_104, TriH104.sideMarkOK_F, TriH104.sideMarkOK_G, ⟨64, TriH104.bndOK_104⟩, Or.inl TriH104.marksG_104⟩
theorem one_s104 : SmallIdExcl ℂ Recs.s104 := ready104.small data104 (by decide) (by decide)
theorem two_s104 : TwoLink 13 3 (srecLink Recs.s104) := ready104.laurent data104
#check one_s104
#print axioms one_s104
#check two_s104
#print axioms two_s104

private theorem data105 : CheckedMarks Recs.s105 TriDI105.cert :=
  ⟨TriH105.certWFX_105, TriH105.sideMarkOK_F, TriH105.sideMarkOK_G, ⟨64, TriH105.bndOK_105⟩, Or.inl TriH105.marksG_105⟩
theorem one_s105 : SmallIdExcl ℂ Recs.s105 := ready105.small data105 (by decide) (by decide)
theorem two_s105 : TwoLink 13 3 (srecLink Recs.s105) := ready105.laurent data105
#check one_s105
#print axioms one_s105
#check two_s105
#print axioms two_s105

private theorem data106 : CheckedMarks Recs.s106 TriDI106.cert :=
  ⟨TriH106.certWFX_106, TriH106.sideMarkOK_F, TriH106.sideMarkOK_G, ⟨64, TriH106.bndOK_106⟩, Or.inl TriH106.marksG_106⟩
theorem one_s106 : SmallIdExcl ℂ Recs.s106 := ready106.small data106 (by decide) (by decide)
theorem two_s106 : TwoLink 13 3 (srecLink Recs.s106) := ready106.laurent data106
#check one_s106
#print axioms one_s106
#check two_s106
#print axioms two_s106

private theorem data107 : CheckedMarks Recs.s107 TriDI107.cert :=
  ⟨TriH107.certWFX_107, TriH107.sideMarkOK_F, TriH107.sideMarkOK_G, ⟨64, TriH107.bndOK_107⟩, Or.inl TriH107.marksG_107⟩
theorem one_s107 : SmallIdExcl ℂ Recs.s107 := ready107.small data107 (by decide) (by decide)
theorem two_s107 : TwoLink 13 3 (srecLink Recs.s107) := ready107.laurent data107
#check one_s107
#print axioms one_s107
#check two_s107
#print axioms two_s107

private theorem data108 : CheckedMarks Recs.s108 TriDI108.cert :=
  ⟨TriH108.certWFX_108, TriH108.sideMarkOK_F, TriH108.sideMarkOK_G, ⟨64, TriH108.bndOK_108⟩, Or.inl TriH108.marksG_108⟩
theorem one_s108 : SmallIdExcl ℂ Recs.s108 := ready108.small data108 (by decide) (by decide)
theorem two_s108 : TwoLink 13 3 (srecLink Recs.s108) := ready108.laurent data108
#check one_s108
#print axioms one_s108
#check two_s108
#print axioms two_s108

private theorem data109 : CheckedMarks Recs.s109 TriDI109.cert :=
  ⟨TriH109.certWFX_109, TriH109.sideMarkOK_F, TriH109.sideMarkOK_G, ⟨64, TriH109.bndOK_109⟩, Or.inl TriH109.marksG_109⟩
theorem one_s109 : SmallIdExcl ℂ Recs.s109 := ready109.small data109 (by decide) (by decide)
theorem two_s109 : TwoLink 13 3 (srecLink Recs.s109) := ready109.laurent data109
#check one_s109
#print axioms one_s109
#check two_s109
#print axioms two_s109

private theorem data110 : CheckedMarks Recs.s110 TriDI110.cert :=
  ⟨TriH110.certWFX_110, TriH110.sideMarkOK_F, TriH110.sideMarkOK_G, ⟨64, TriH110.bndOK_110⟩, Or.inl TriH110.marksG_110⟩
theorem one_s110 : SmallIdExcl ℂ Recs.s110 := ready110.small data110 (by decide) (by decide)
theorem two_s110 : TwoLink 14 3 (srecLink Recs.s110) := ready110.laurent data110
#check one_s110
#print axioms one_s110
#check two_s110
#print axioms two_s110

private theorem data111 : CheckedMarks Recs.s111 TriDI111.cert :=
  ⟨TriH111.certWFX_111, TriH111.sideMarkOK_F, TriH111.sideMarkOK_G, ⟨64, TriH111.bndOK_111⟩, Or.inl TriH111.marksG_111⟩
theorem one_s111 : SmallIdExcl ℂ Recs.s111 := ready111.small data111 (by decide) (by decide)
theorem two_s111 : TwoLink 14 3 (srecLink Recs.s111) := ready111.laurent data111
#check one_s111
#print axioms one_s111
#check two_s111
#print axioms two_s111

private theorem data112 : CheckedMarks Recs.s112 TriDI112.cert :=
  ⟨TriH112.certWFX_112, TriH112.sideMarkOK_F, TriH112.sideMarkOK_G, ⟨64, TriH112.bndOK_112⟩, Or.inl TriH112.marksG_112⟩
theorem one_s112 : SmallIdExcl ℂ Recs.s112 := ready112.small data112 (by decide) (by decide)
theorem two_s112 : TwoLink 14 3 (srecLink Recs.s112) := ready112.laurent data112
#check one_s112
#print axioms one_s112
#check two_s112
#print axioms two_s112

private theorem data113 : CheckedMarks Recs.s113 TriDI113.cert :=
  ⟨TriH113.certWFX_113, TriH113.sideMarkOK_F, TriH113.sideMarkOK_G, ⟨64, TriH113.bndOK_113⟩, Or.inl TriH113.marksG_113⟩
theorem one_s113 : SmallIdExcl ℂ Recs.s113 := ready113.small data113 (by decide) (by decide)
theorem two_s113 : TwoLink 14 3 (srecLink Recs.s113) := ready113.laurent data113
#check one_s113
#print axioms one_s113
#check two_s113
#print axioms two_s113

private theorem data114 : CheckedMarks Recs.s114 TriDI114.cert :=
  ⟨TriH114.certWFX_114, TriH114.sideMarkOK_F, TriH114.sideMarkOK_G, ⟨64, TriH114.bndOK_114⟩, Or.inl TriH114.marksG_114⟩
theorem one_s114 : SmallIdExcl ℂ Recs.s114 := ready114.small data114 (by decide) (by decide)
theorem two_s114 : TwoLink 15 3 (srecLink Recs.s114) := ready114.laurent data114
#check one_s114
#print axioms one_s114
#check two_s114
#print axioms two_s114

private theorem data115 : CheckedMarks Recs.s115 TriDI115.cert :=
  ⟨TriH115.certWFX_115, TriH115.sideMarkOK_F, TriH115.sideMarkOK_G, ⟨64, TriH115.bndOK_115⟩, Or.inl TriH115.marksG_115⟩
theorem one_s115 : SmallIdExcl ℂ Recs.s115 := ready115.small data115 (by decide) (by decide)
theorem two_s115 : TwoLink 15 3 (srecLink Recs.s115) := ready115.laurent data115
#check one_s115
#print axioms one_s115
#check two_s115
#print axioms two_s115

private theorem data116 : CheckedMarks Recs.s116 TriDI116.cert :=
  ⟨TriH116.certWFX_116, TriH116.sideMarkOK_F, TriH116.sideMarkOK_G, ⟨64, TriH116.bndOK_116⟩, Or.inl TriH116.marksG_116⟩
theorem one_s116 : SmallIdExcl ℂ Recs.s116 := ready116.small data116 (by decide) (by decide)
theorem two_s116 : TwoLink 15 3 (srecLink Recs.s116) := ready116.laurent data116
#check one_s116
#print axioms one_s116
#check two_s116
#print axioms two_s116

private theorem data117 : CheckedMarks Recs.s117 TriDI117.cert :=
  ⟨TriH117.certWFX_117, TriH117.sideMarkOK_F, TriH117.sideMarkOK_G, ⟨64, TriH117.bndOK_117⟩, Or.inl TriH117.marksG_117⟩
theorem one_s117 : SmallIdExcl ℂ Recs.s117 := ready117.small data117 (by decide) (by decide)
theorem two_s117 : TwoLink 16 3 (srecLink Recs.s117) := ready117.laurent data117
#check one_s117
#print axioms one_s117
#check two_s117
#print axioms two_s117

private theorem data118 : CheckedMarks Recs.s118 TriDI118.cert :=
  ⟨TriH118.certWFX_118, TriH118.sideMarkOK_F, TriH118.sideMarkOK_G, ⟨64, TriH118.bndOK_118⟩, Or.inl TriH118.marksG_118⟩
theorem one_s118 : SmallIdExcl ℂ Recs.s118 := ready118.small data118 (by decide) (by decide)
theorem two_s118 : TwoLink 17 3 (srecLink Recs.s118) := ready118.laurent data118
#check one_s118
#print axioms one_s118
#check two_s118
#print axioms two_s118

private theorem data119 : CheckedMarks Recs.s119 TriDI119.cert :=
  ⟨TriH119.certWFX_119, TriH119.sideMarkOK_F, TriH119.sideMarkOK_G, ⟨64, TriH119.bndOK_119⟩, Or.inl TriH119.marksG_119⟩
theorem one_s119 : SmallIdExcl ℂ Recs.s119 := ready119.small data119 (by decide) (by decide)
theorem two_s119 : TwoLink 18 3 (srecLink Recs.s119) := ready119.laurent data119
#check one_s119
#print axioms one_s119
#check two_s119
#print axioms two_s119

private theorem data120 : CheckedMarks Recs.s120 TriDI120.cert :=
  ⟨TriH120.certWFX_120, TriH120.sideMarkOK_F, TriH120.sideMarkOK_G, ⟨64, TriH120.bndOK_120⟩, Or.inl TriH120.marksG_120⟩
theorem one_s120 : SmallIdExcl ℂ Recs.s120 := ready120.small data120 (by decide) (by decide)
theorem two_s120 : TwoLink 19 3 (srecLink Recs.s120) := ready120.laurent data120
#check one_s120
#print axioms one_s120
#check two_s120
#print axioms two_s120

private theorem data126 : CheckedMarks Recs.s126 TriDI126.cert :=
  ⟨TriH126.certWFX_126, TriH126.sideMarkOK_F, TriH126.sideMarkOK_G, ⟨64, TriH126.bndOK_126⟩, Or.inl TriH126.marksG_126⟩
theorem one_s126 : SmallIdExcl ℂ Recs.s126 := ready126.small data126 (by decide) (by decide)
theorem two_s126 : TwoLink 6 4 (srecLink Recs.s126) := ready126.laurent data126
#check one_s126
#print axioms one_s126
#check two_s126
#print axioms two_s126

private theorem data127 : CheckedMarks Recs.s127 TriDI127.cert :=
  ⟨TriH127.certWFX_127, TriH127.sideMarkOK_F, TriH127.sideMarkOK_G, ⟨64, TriH127.bndOK_127⟩, Or.inl TriH127.marksG_127⟩
theorem one_s127 : SmallIdExcl ℂ Recs.s127 := ready127.small data127 (by decide) (by decide)
theorem two_s127 : TwoLink 6 4 (srecLink Recs.s127) := ready127.laurent data127
#check one_s127
#print axioms one_s127
#check two_s127
#print axioms two_s127

private theorem data128 : CheckedMarks Recs.s128 TriDI128.cert :=
  ⟨TriH128.certWFX_128, TriH128.sideMarkOK_F, TriH128.sideMarkOK_G, ⟨64, TriH128.bndOK_128⟩, Or.inl TriH128.marksG_128⟩
theorem one_s128 : SmallIdExcl ℂ Recs.s128 := ready128.small data128 (by decide) (by decide)
theorem two_s128 : TwoLink 6 4 (srecLink Recs.s128) := ready128.laurent data128
#check one_s128
#print axioms one_s128
#check two_s128
#print axioms two_s128

private theorem data129 : CheckedMarks Recs.s129 TriDI129.cert :=
  ⟨TriH129.certWFX_129, TriH129.sideMarkOK_F, TriH129.sideMarkOK_G, ⟨64, TriH129.bndOK_129⟩, Or.inl TriH129.marksG_129⟩
theorem one_s129 : SmallIdExcl ℂ Recs.s129 := ready129.small data129 (by decide) (by decide)
theorem two_s129 : TwoLink 6 4 (srecLink Recs.s129) := ready129.laurent data129
#check one_s129
#print axioms one_s129
#check two_s129
#print axioms two_s129

private theorem data130 : CheckedMarks Recs.s130 TriDI130.cert :=
  ⟨TriH130.certWFX_130, TriH130.sideMarkOK_F, TriH130.sideMarkOK_G, ⟨64, TriH130.bndOK_130⟩, Or.inl TriH130.marksG_130⟩
theorem one_s130 : SmallIdExcl ℂ Recs.s130 := ready130.small data130 (by decide) (by decide)
theorem two_s130 : TwoLink 6 4 (srecLink Recs.s130) := ready130.laurent data130
#check one_s130
#print axioms one_s130
#check two_s130
#print axioms two_s130

private theorem data131 : CheckedMarks Recs.s131 TriDI131.cert :=
  ⟨TriH131.certWFX_131, TriH131.sideMarkOK_F, TriH131.sideMarkOK_G, ⟨64, TriH131.bndOK_131⟩, Or.inl TriH131.marksG_131⟩
theorem one_s131 : SmallIdExcl ℂ Recs.s131 := ready131.small data131 (by decide) (by decide)
theorem two_s131 : TwoLink 6 4 (srecLink Recs.s131) := ready131.laurent data131
#check one_s131
#print axioms one_s131
#check two_s131
#print axioms two_s131

private theorem data132 : CheckedMarks Recs.s132 TriDI132.cert :=
  ⟨TriH132.certWFX_132, TriH132.sideMarkOK_F, TriH132.sideMarkOK_G, ⟨64, TriH132.bndOK_132⟩, Or.inl TriH132.marksG_132⟩
theorem one_s132 : SmallIdExcl ℂ Recs.s132 := ready132.small data132 (by decide) (by decide)
theorem two_s132 : TwoLink 6 4 (srecLink Recs.s132) := ready132.laurent data132
#check one_s132
#print axioms one_s132
#check two_s132
#print axioms two_s132

private theorem data133 : CheckedMarks Recs.s133 TriDI133.cert :=
  ⟨TriH133.certWFX_133, TriH133.sideMarkOK_F, TriH133.sideMarkOK_G, ⟨64, TriH133.bndOK_133⟩, Or.inl TriH133.marksG_133⟩
theorem one_s133 : SmallIdExcl ℂ Recs.s133 := ready133.small data133 (by decide) (by decide)
theorem two_s133 : TwoLink 6 4 (srecLink Recs.s133) := ready133.laurent data133
#check one_s133
#print axioms one_s133
#check two_s133
#print axioms two_s133

private theorem data134 : CheckedMarks Recs.s134 TriDI134.cert :=
  ⟨TriH134.certWFX_134, TriH134.sideMarkOK_F, TriH134.sideMarkOK_G, ⟨64, TriH134.bndOK_134⟩, Or.inl TriH134.marksG_134⟩
theorem one_s134 : SmallIdExcl ℂ Recs.s134 := ready134.small data134 (by decide) (by decide)
theorem two_s134 : TwoLink 6 4 (srecLink Recs.s134) := ready134.laurent data134
#check one_s134
#print axioms one_s134
#check two_s134
#print axioms two_s134

private theorem data135 : CheckedMarks Recs.s135 TriDI135.cert :=
  ⟨TriH135.certWFX_135, TriH135.sideMarkOK_F, TriH135.sideMarkOK_G, ⟨64, TriH135.bndOK_135⟩, Or.inl TriH135.marksG_135⟩
theorem one_s135 : SmallIdExcl ℂ Recs.s135 := ready135.small data135 (by decide) (by decide)
theorem two_s135 : TwoLink 6 4 (srecLink Recs.s135) := ready135.laurent data135
#check one_s135
#print axioms one_s135
#check two_s135
#print axioms two_s135

private theorem data136 : CheckedMarks Recs.s136 TriDI136.cert :=
  ⟨TriH136.certWFX_136, TriH136.sideMarkOK_F, TriH136.sideMarkOK_G, ⟨64, TriH136.bndOK_136⟩, Or.inl TriH136.marksG_136⟩
theorem one_s136 : SmallIdExcl ℂ Recs.s136 := ready136.small data136 (by decide) (by decide)
theorem two_s136 : TwoLink 6 4 (srecLink Recs.s136) := ready136.laurent data136
#check one_s136
#print axioms one_s136
#check two_s136
#print axioms two_s136

private theorem data137 : CheckedMarks Recs.s137 TriDI137.cert :=
  ⟨TriH137.certWFX_137, TriH137.sideMarkOK_F, TriH137.sideMarkOK_G, ⟨64, TriH137.bndOK_137⟩, Or.inl TriH137.marksG_137⟩
theorem one_s137 : SmallIdExcl ℂ Recs.s137 := ready137.small data137 (by decide) (by decide)
theorem two_s137 : TwoLink 6 4 (srecLink Recs.s137) := ready137.laurent data137
#check one_s137
#print axioms one_s137
#check two_s137
#print axioms two_s137

private theorem data138 : CheckedMarks Recs.s138 TriDI138.cert :=
  ⟨TriH138.certWFX_138, TriH138.sideMarkOK_F, TriH138.sideMarkOK_G, ⟨64, TriH138.bndOK_138⟩, Or.inl TriH138.marksG_138⟩
theorem one_s138 : SmallIdExcl ℂ Recs.s138 := ready138.small data138 (by decide) (by decide)
theorem two_s138 : TwoLink 7 4 (srecLink Recs.s138) := ready138.laurent data138
#check one_s138
#print axioms one_s138
#check two_s138
#print axioms two_s138

private theorem data139 : CheckedMarks Recs.s139 TriDI139.cert :=
  ⟨TriH139.certWFX_139, TriH139.sideMarkOK_F, TriH139.sideMarkOK_G, ⟨64, TriH139.bndOK_139⟩, Or.inl TriH139.marksG_139⟩
theorem one_s139 : SmallIdExcl ℂ Recs.s139 := ready139.small data139 (by decide) (by decide)
theorem two_s139 : TwoLink 7 4 (srecLink Recs.s139) := ready139.laurent data139
#check one_s139
#print axioms one_s139
#check two_s139
#print axioms two_s139

private theorem data140 : CheckedMarks Recs.s140 TriDI140.cert :=
  ⟨TriH140.certWFX_140, TriH140.sideMarkOK_F, TriH140.sideMarkOK_G, ⟨64, TriH140.bndOK_140⟩, Or.inl TriH140.marksG_140⟩
theorem one_s140 : SmallIdExcl ℂ Recs.s140 := ready140.small data140 (by decide) (by decide)
theorem two_s140 : TwoLink 7 4 (srecLink Recs.s140) := ready140.laurent data140
#check one_s140
#print axioms one_s140
#check two_s140
#print axioms two_s140

private theorem data141 : CheckedMarks Recs.s141 TriDI141.cert :=
  ⟨TriH141.certWFX_141, TriH141.sideMarkOK_F, TriH141.sideMarkOK_G, ⟨64, TriH141.bndOK_141⟩, Or.inl TriH141.marksG_141⟩
theorem one_s141 : SmallIdExcl ℂ Recs.s141 := ready141.small data141 (by decide) (by decide)
theorem two_s141 : TwoLink 7 4 (srecLink Recs.s141) := ready141.laurent data141
#check one_s141
#print axioms one_s141
#check two_s141
#print axioms two_s141

private theorem data142 : CheckedMarks Recs.s142 TriDI142.cert :=
  ⟨TriH142.certWFX_142, TriH142.sideMarkOK_F, TriH142.sideMarkOK_G, ⟨64, TriH142.bndOK_142⟩, Or.inl TriH142.marksG_142⟩
theorem one_s142 : SmallIdExcl ℂ Recs.s142 := ready142.small data142 (by decide) (by decide)
theorem two_s142 : TwoLink 8 4 (srecLink Recs.s142) := ready142.laurent data142
#check one_s142
#print axioms one_s142
#check two_s142
#print axioms two_s142

private theorem data143 : CheckedMarks Recs.s143 TriDI143.cert :=
  ⟨TriH143.certWFX_143, TriH143.sideMarkOK_F, TriH143.sideMarkOK_G, ⟨64, TriH143.bndOK_143⟩, Or.inl TriH143.marksG_143⟩
theorem one_s143 : SmallIdExcl ℂ Recs.s143 := ready143.small data143 (by decide) (by decide)
theorem two_s143 : TwoLink 9 4 (srecLink Recs.s143) := ready143.laurent data143
#check one_s143
#print axioms one_s143
#check two_s143
#print axioms two_s143
end JSP773.TriLink
