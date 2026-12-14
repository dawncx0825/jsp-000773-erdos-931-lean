import JSP773.TriLink48
import JSP773.TriG103
import JSP773.TriG113
import JSP773.TriG123
import JSP773.TriG133
import JSP773.TriG143
import JSP773.TriG153
import JSP773.TriG163
import JSP773.TriG173
import JSP773.TriG183
import JSP773.TriG193
import JSP773.TriG64
import JSP773.TriG74
import JSP773.TriG83
import JSP773.TriG84
import JSP773.TriG93
import JSP773.TriG94
namespace JSP773.TriLink
open JSP773.DChain JSP773.TriC0 JSP773.TriD JSP773.Cert

open TriDI043 in
theorem ready43 : Ready Recs.s43 TriDI043.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 7 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i043 hm hn (by omega) hf hg
#check ready43
#print axioms ready43

open TriDI044 in
theorem ready44 : Ready Recs.s44 TriDI044.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 12 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 12 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 12 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i044 hm hn (by omega) hf hg
#check ready44
#print axioms ready44

open TriDI045 in
theorem ready45 : Ready Recs.s45 TriDI045.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 12 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change 12 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 12 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i045 hm hn (by omega) (by omega) hf hg
#check ready45
#print axioms ready45

open TriDI046 in
theorem ready46 : Ready Recs.s46 TriDI046.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (23) + (n : ℤ) * (-9)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 5 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i046 hm hn (by omega) hf hg
#check ready46
#print axioms ready46

open TriDI047 in
theorem ready47 : Ready Recs.s47 TriDI047.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 5 < 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (13) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 5 < 13 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 5 < 13 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i047 hm hn (by omega) (by omega) hf hg
#check ready47
#print axioms ready47

open TriDI048 in
theorem ready48 : Ready Recs.s48 TriDI048.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (34) + (n : ℤ) * (-13)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 13 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 13 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i048 hm hn (by omega) hf hg
#check ready48
#print axioms ready48

open TriDI049 in
theorem ready49 : Ready Recs.s49 TriDI049.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 13 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (8) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change 13 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 8 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 13 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 8 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i049 hm hn (by omega) (by omega) hf hg
#check ready49
#print axioms ready49

open TriDI050 in
theorem ready50 : Ready Recs.s50 TriDI050.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 8 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 8 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i050 hm hn (by omega) hf hg
#check ready50
#print axioms ready50

open TriDI051 in
theorem ready51 : Ready Recs.s51 TriDI051.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 8 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 4 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change 8 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 4 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 8 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 4 < 11 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i051 hm hn (by omega) (by omega) hf hg
#check ready51
#print axioms ready51

open TriDI052 in
theorem ready52 : Ready Recs.s52 TriDI052.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (25) + (n : ℤ) * (-9)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 11 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 11 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i052 hm hn (by omega) hf hg
#check ready52
#print axioms ready52

open TriDI053 in
theorem ready53 : Ready Recs.s53 TriDI053.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 5 < 14 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-11) + (n : ℤ) * (4)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 5 < 14 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 5 < 14 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i053 hm hn (by omega) (by omega) hf hg
#check ready53
#print axioms ready53

open TriDI054 in
theorem ready54 : Ready Recs.s54 TriDI054.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 14 * (m : ℤ) at h
    change 0 < (m : ℤ) * (17) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 14 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 14 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i054 hm hn (by omega) hf hg
#check ready54
#print axioms ready54

open TriDI055 in
theorem ready55 : Ready Recs.s55 TriDI055.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 14 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (6) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change 14 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 14 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i055 hm hn (by omega) (by omega) hf hg
#check ready55
#print axioms ready55

open TriDI056 in
theorem ready56 : Ready Recs.s56 TriDI056.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (10) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i056 hm hn (by omega) hf hg
#check ready56
#print axioms ready56

open TriDI057 in
theorem ready57 : Ready Recs.s57 TriDI057.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 3 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-3) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 3 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 3 < 11 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i057 hm hn (by omega) (by omega) hf hg
#check ready57
#print axioms ready57

open TriDI058 in
theorem ready58 : Ready Recs.s58 TriDI058.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (15) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i058 hm hn (by omega) hf hg
#check ready58
#print axioms ready58

open TriDI059 in
theorem ready59 : Ready Recs.s59 TriDI059.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-11) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    exact TriG83.JvalG_ne_zero_i059 hm hn (by omega) (by omega) hf hg
#check ready59
#print axioms ready59

open TriDI060 in
theorem ready60 : Ready Recs.s60 TriDI060.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (19) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i060 hm hn (by omega) hf hg
#check ready60
#print axioms ready60

open TriDI061 in
theorem ready61 : Ready Recs.s61 TriDI061.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 4 < 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (13) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 4 < 13 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 4 < 13 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i061 hm hn (by omega) (by omega) hf hg
#check ready61
#print axioms ready61

open TriDI062 in
theorem ready62 : Ready Recs.s62 TriDI062.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 13 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 13 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i062 hm hn (by omega) hf hg
#check ready62
#print axioms ready62

open TriDI063 in
theorem ready63 : Ready Recs.s63 TriDI063.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 13 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 3 < 10 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-13) + (n : ℤ) * (4)
    omega
  slack := by
    intro m n hm hn h
    change 13 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 3 < 10 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 13 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 3 < 10 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i063 hm hn (by omega) (by omega) hf hg
#check ready63
#print axioms ready63

open TriDI064 in
theorem ready64 : Ready Recs.s64 TriDI064.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 10 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-13) + (n : ℤ) * (4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 10 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 10 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i064 hm hn (by omega) hf hg
#check ready64
#print axioms ready64

open TriDI065 in
theorem ready65 : Ready Recs.s65 TriDI065.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 10 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change 10 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 10 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i065 hm hn (by omega) (by omega) hf hg
#check ready65
#print axioms ready65

open TriDI066 in
theorem ready66 : Ready Recs.s66 TriDI066.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (18) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i066 hm hn (by omega) hf hg
#check ready66
#print axioms ready66

open TriDI067 in
theorem ready67 : Ready Recs.s67 TriDI067.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 7 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-7) + (n : ℤ) * (2)
    omega
  slack := by
    intro m n hm hn h
    change 7 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 7 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i067 hm hn (by omega) (by omega) hf hg
#check ready67
#print axioms ready67

open TriDI068 in
theorem ready68 : Ready Recs.s68 TriDI068.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (9) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i068 hm hn (by omega) hf hg
#check ready68
#print axioms ready68

open TriDI069 in
theorem ready69 : Ready Recs.s69 TriDI069.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 4 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 4 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 4 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    exact TriG93.JvalG_ne_zero_i069 hm hn (by omega) (by omega) hf hg
#check ready69
#print axioms ready69

open TriDI070 in
theorem ready70 : Ready Recs.s70 TriDI070.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (13) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i070 hm hn (by omega) hf hg
#check ready70
#print axioms ready70

open TriDI071 in
theorem ready71 : Ready Recs.s71 TriDI071.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (20) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 13 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 13 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i071 hm hn (by omega) hf hg
#check ready71
#print axioms ready71

open TriDI072 in
theorem ready72 : Ready Recs.s72 TriDI072.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 7 = 23 * (m : ℤ) at h
    change 0 < (m : ℤ) * (20) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 7 = 23 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 7 = 23 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i072 hm hn (by omega) hf hg
#check ready72
#print axioms ready72

open TriDI073 in
theorem ready73 : Ready Recs.s73 TriDI073.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 10 = 33 * (m : ℤ) at h
    change 0 < (m : ℤ) * (20) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 10 = 33 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 10 = 33 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i073 hm hn (by omega) hf hg
#check ready73
#print axioms ready73

open TriDI074 in
theorem ready74 : Ready Recs.s74 TriDI074.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 33 * (m : ℤ) < (n : ℤ) * 10 ∧ (n : ℤ) * 3 < 10 * (m : ℤ) at h
    change 0 < (m : ℤ) * (20) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change 33 * (m : ℤ) < (n : ℤ) * 10 ∧ (n : ℤ) * 3 < 10 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 33 * (m : ℤ) < (n : ℤ) * 10 ∧ (n : ℤ) * 3 < 10 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i074 hm hn (by omega) (by omega) hf hg
#check ready74
#print axioms ready74

open TriDI075 in
theorem ready75 : Ready Recs.s75 TriDI075.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 10 * (m : ℤ) at h
    change 0 < (m : ℤ) * (17) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 10 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 10 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i075 hm hn (by omega) hf hg
#check ready75
#print axioms ready75

open TriDI076 in
theorem ready76 : Ready Recs.s76 TriDI076.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 10 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change 10 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 10 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i076 hm hn (by omega) (by omega) hf hg
#check ready76
#print axioms ready76

open TriDI077 in
theorem ready77 : Ready Recs.s77 TriDI077.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (25) + (n : ℤ) * (-7)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i077 hm hn (by omega) hf hg
#check ready77
#print axioms ready77

open TriDI078 in
theorem ready78 : Ready Recs.s78 TriDI078.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 7 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change 7 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 7 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 11 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i078 hm hn (by omega) (by omega) hf hg
#check ready78
#print axioms ready78

open TriDI079 in
theorem ready79 : Ready Recs.s79 TriDI079.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (15) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i079 hm hn (by omega) hf hg
#check ready79
#print axioms ready79

open TriDI080 in
theorem ready80 : Ready Recs.s80 TriDI080.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-11) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 4 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i080 hm hn (by omega) (by omega) hf hg
#check ready80
#print axioms ready80

open TriDI081 in
theorem ready81 : Ready Recs.s81 TriDI081.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (17) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i081 hm hn (by omega) hf hg
#check ready81
#print axioms ready81

open TriDI082 in
theorem ready82 : Ready Recs.s82 TriDI082.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 4 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 4 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 4 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i082 hm hn (by omega) (by omega) hf hg
#check ready82
#print axioms ready82

open TriDI083 in
theorem ready83 : Ready Recs.s83 TriDI083.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-13) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i083 hm hn (by omega) hf hg
#check ready83
#print axioms ready83

open TriDI084 in
theorem ready84 : Ready Recs.s84 TriDI084.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 9 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 5 * (m : ℤ) at h
    exact TriG103.JvalG_ne_zero_i084 hm hn (by omega) (by omega) hf hg
#check ready84
#print axioms ready84

open TriDI085 in
theorem ready85 : Ready Recs.s85 TriDI085.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (36) + (n : ℤ) * (-10)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 7 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i085 hm hn (by omega) hf hg
#check ready85
#print axioms ready85

open TriDI086 in
theorem ready86 : Ready Recs.s86 TriDI086.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (15) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 11 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i086 hm hn (by omega) hf hg
#check ready86
#print axioms ready86

open TriDI087 in
theorem ready87 : Ready Recs.s87 TriDI087.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 15 * (m : ℤ) at h
    change 0 < (m : ℤ) * (38) + (n : ℤ) * (-10)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 15 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 15 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i087 hm hn (by omega) hf hg
#check ready87
#print axioms ready87

open TriDI088 in
theorem ready88 : Ready Recs.s88 TriDI088.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 19 * (m : ℤ) at h
    change 0 < (m : ℤ) * (8) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 19 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 19 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i088 hm hn (by omega) hf hg
#check ready88
#print axioms ready88

open TriDI089 in
theorem ready89 : Ready Recs.s89 TriDI089.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 17 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 17 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 17 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i089 hm hn (by omega) hf hg
#check ready89
#print axioms ready89

open TriDI090 in
theorem ready90 : Ready Recs.s90 TriDI090.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 13 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 13 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i090 hm hn (by omega) hf hg
#check ready90
#print axioms ready90

open TriDI091 in
theorem ready91 : Ready Recs.s91 TriDI091.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 22 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-13) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 22 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 22 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i091 hm hn (by omega) hf hg
#check ready91
#print axioms ready91

open TriDI092 in
theorem ready92 : Ready Recs.s92 TriDI092.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 7 = 31 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-22) + (n : ℤ) * (5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 7 = 31 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 7 = 31 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i092 hm hn (by omega) hf hg
#check ready92
#print axioms ready92

open TriDI093 in
theorem ready93 : Ready Recs.s93 TriDI093.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 31 * (m : ℤ) < (n : ℤ) * 7 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-31) + (n : ℤ) * (7)
    omega
  slack := by
    intro m n hm hn h
    change 31 * (m : ℤ) < (n : ℤ) * 7 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 31 * (m : ℤ) < (n : ℤ) * 7 ∧ (n : ℤ) * 2 < 9 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i093 hm hn (by omega) (by omega) hf hg
#check ready93
#print axioms ready93

open TriDI094 in
theorem ready94 : Ready Recs.s94 TriDI094.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i094 hm hn (by omega) hf hg
#check ready94
#print axioms ready94

open TriDI095 in
theorem ready95 : Ready Recs.s95 TriDI095.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 9 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 5 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i095 hm hn (by omega) (by omega) hf hg
#check ready95
#print axioms ready95

open TriDI096 in
theorem ready96 : Ready Recs.s96 TriDI096.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (16) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i096 hm hn (by omega) hf hg
#check ready96
#print axioms ready96

open TriDI097 in
theorem ready97 : Ready Recs.s97 TriDI097.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-5) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 11 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i097 hm hn (by omega) (by omega) hf hg
#check ready97
#print axioms ready97

open TriDI098 in
theorem ready98 : Ready Recs.s98 TriDI098.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (17) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact TriG113.JvalG_ne_zero_i098 hm hn (by omega) hf hg
#check ready98
#print axioms ready98

open TriDI099 in
theorem ready99 : Ready Recs.s99 TriDI099.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-3) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 4 * (m : ℤ) at h
    exact TriG123.JvalG_ne_zero_i099 hm hn (by omega) hf hg
#check ready99
#print axioms ready99

open TriDI100 in
theorem ready100 : Ready Recs.s100 TriDI100.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (14) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact TriG123.JvalG_ne_zero_i100 hm hn (by omega) hf hg
#check ready100
#print axioms ready100

open TriDI101 in
theorem ready101 : Ready Recs.s101 TriDI101.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 1 < 6 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-5) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 1 < 6 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 1 < 6 * (m : ℤ) at h
    exact TriG123.JvalG_ne_zero_i101 hm hn (by omega) (by omega) hf hg
#check ready101
#print axioms ready101

open TriDI102 in
theorem ready102 : Ready Recs.s102 TriDI102.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-29) + (n : ℤ) * (6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact TriG123.JvalG_ne_zero_i102 hm hn (by omega) hf hg
#check ready102
#print axioms ready102

open TriDI103 in
theorem ready103 : Ready Recs.s103 TriDI103.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (10) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 9 * (m : ℤ) at h
    exact TriG133.JvalG_ne_zero_i103 hm hn (by omega) hf hg
#check ready103
#print axioms ready103

open TriDI104 in
theorem ready104 : Ready Recs.s104 TriDI104.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-29) + (n : ℤ) * (6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact TriG133.JvalG_ne_zero_i104 hm hn (by omega) hf hg
#check ready104
#print axioms ready104

open TriDI105 in
theorem ready105 : Ready Recs.s105 TriDI105.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 16 * (m : ℤ) at h
    change 0 < (m : ℤ) * (27) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 16 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 16 * (m : ℤ) at h
    exact TriG133.JvalG_ne_zero_i105 hm hn (by omega) hf hg
#check ready105
#print axioms ready105

open TriDI106 in
theorem ready106 : Ready Recs.s106 TriDI106.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 8 = 43 * (m : ℤ) at h
    change 0 < (m : ℤ) * (27) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 8 = 43 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 8 = 43 * (m : ℤ) at h
    exact TriG133.JvalG_ne_zero_i106 hm hn (by omega) hf hg
#check ready106
#print axioms ready106

open TriDI107 in
theorem ready107 : Ready Recs.s107 TriDI107.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 43 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 1 < 6 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-16) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change 43 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 1 < 6 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 43 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 1 < 6 * (m : ℤ) at h
    exact TriG133.JvalG_ne_zero_i107 hm hn (by omega) (by omega) hf hg
#check ready107
#print axioms ready107

open TriDI108 in
theorem ready108 : Ready Recs.s108 TriDI108.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    change 0 < (m : ℤ) * (19) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    exact TriG133.JvalG_ne_zero_i108 hm hn (by omega) hf hg
#check ready108
#print axioms ready108

open TriDI109 in
theorem ready109 : Ready Recs.s109 TriDI109.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 6 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-6) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 6 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 13 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 6 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 13 * (m : ℤ) at h
    exact TriG133.JvalG_ne_zero_i109 hm hn (by omega) (by omega) hf hg
#check ready109
#print axioms ready109

open TriDI110 in
theorem ready110 : Ready Recs.s110 TriDI110.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (6) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact TriG143.JvalG_ne_zero_i110 hm hn (by omega) hf hg
#check ready110
#print axioms ready110

open TriDI111 in
theorem ready111 : Ready Recs.s111 TriDI111.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-16) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 11 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 11 * (m : ℤ) at h
    exact TriG143.JvalG_ne_zero_i111 hm hn (by omega) hf hg
#check ready111
#print axioms ready111

open TriDI112 in
theorem ready112 : Ready Recs.s112 TriDI112.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 23 * (m : ℤ) at h
    change 0 < (m : ℤ) * (6) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 23 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 23 * (m : ℤ) at h
    exact TriG143.JvalG_ne_zero_i112 hm hn (by omega) hf hg
#check ready112
#print axioms ready112

open TriDI113 in
theorem ready113 : Ready Recs.s113 TriDI113.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-5) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    exact TriG143.JvalG_ne_zero_i113 hm hn (by omega) hf hg
#check ready113
#print axioms ready113

open TriDI114 in
theorem ready114 : Ready Recs.s114 TriDI114.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (51) + (n : ℤ) * (-10)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 5 * (m : ℤ) at h
    exact TriG153.JvalG_ne_zero_i114 hm hn (by omega) hf hg
#check ready114
#print axioms ready114

open TriDI115 in
theorem ready115 : Ready Recs.s115 TriDI115.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    change 0 < (m : ℤ) * (19) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 6 * (m : ℤ) at h
    exact TriG153.JvalG_ne_zero_i115 hm hn (by omega) hf hg
#check ready115
#print axioms ready115

open TriDI116 in
theorem ready116 : Ready Recs.s116 TriDI116.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (22) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    exact TriG153.JvalG_ne_zero_i116 hm hn (by omega) hf hg
#check ready116
#print axioms ready116

open TriDI117 in
theorem ready117 : Ready Recs.s117 TriDI117.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-48) + (n : ℤ) * (7)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    exact TriG163.JvalG_ne_zero_i117 hm hn (by omega) hf hg
#check ready117
#print axioms ready117

open TriDI118 in
theorem ready118 : Ready Recs.s118 TriDI118.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (8) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 7 * (m : ℤ) at h
    exact TriG173.JvalG_ne_zero_i118 hm hn (by omega) hf hg
#check ready118
#print axioms ready118

open TriDI119 in
theorem ready119 : Ready Recs.s119 TriDI119.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (25) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 8 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 8 * (m : ℤ) at h
    exact TriG183.JvalG_ne_zero_i119 hm hn (by omega) hf hg
#check ready119
#print axioms ready119

open TriDI120 in
theorem ready120 : Ready Recs.s120 TriDI120.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (41) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 8 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 8 * (m : ℤ) at h
    exact TriG193.JvalG_ne_zero_i120 hm hn (by omega) hf hg
#check ready120
#print axioms ready120

open TriDI126 in
theorem ready126 : Ready Recs.s126 TriDI126.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (4) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 5 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i126 hm hn (by omega) hf hg
#check ready126
#print axioms ready126

open TriDI127 in
theorem ready127 : Ready Recs.s127 TriDI127.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (27) + (n : ℤ) * (-20)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 4 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 4 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i127 hm hn (by omega) hf hg
#check ready127
#print axioms ready127

open TriDI128 in
theorem ready128 : Ready Recs.s128 TriDI128.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 14 = 19 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-8)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 14 = 19 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 14 = 19 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i128 hm hn (by omega) hf hg
#check ready128
#print axioms ready128

open TriDI129 in
theorem ready129 : Ready Recs.s129 TriDI129.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 19 * (m : ℤ) < (n : ℤ) * 14 ∧ (n : ℤ) * 8 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-8)
    omega
  slack := by
    intro m n hm hn h
    change 19 * (m : ℤ) < (n : ℤ) * 14 ∧ (n : ℤ) * 8 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 19 * (m : ℤ) < (n : ℤ) * 14 ∧ (n : ℤ) * 8 < 11 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i129 hm hn (by omega) (by omega) hf hg
#check ready129
#print axioms ready129

open TriDI130 in
theorem ready130 : Ready Recs.s130 TriDI130.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 8 = 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 8 = 11 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 8 = 11 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i130 hm hn (by omega) hf hg
#check ready130
#print axioms ready130

open TriDI131 in
theorem ready131 : Ready Recs.s131 TriDI131.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i131 hm hn (by omega) (by omega) hf hg
#check ready131
#print axioms ready131

open TriDI132 in
theorem ready132 : Ready Recs.s132 TriDI132.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 3 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 3 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i132 hm hn (by omega) hf hg
#check ready132
#print axioms ready132

open TriDI133 in
theorem ready133 : Ready Recs.s133 TriDI133.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 3 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i133 hm hn (by omega) (by omega) hf hg
#check ready133
#print axioms ready133

open TriDI134 in
theorem ready134 : Ready Recs.s134 TriDI134.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-13) + (n : ℤ) * (8)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 5 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i134 hm hn (by omega) hf hg
#check ready134
#print axioms ready134

open TriDI135 in
theorem ready135 : Ready Recs.s135 TriDI135.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (2) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 9 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i135 hm hn (by omega) (by omega) hf hg
#check ready135
#print axioms ready135

open TriDI136 in
theorem ready136 : Ready Recs.s136 TriDI136.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 9 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 9 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i136 hm hn (by omega) hf hg
#check ready136
#print axioms ready136

open TriDI137 in
theorem ready137 : Ready Recs.s137 TriDI137.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (2) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 9 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact TriG64.JvalG_ne_zero_i137 hm hn (by omega) (by omega) hf hg
#check ready137
#print axioms ready137

open TriDI138 in
theorem ready138 : Ready Recs.s138 TriDI138.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (14) + (n : ℤ) * (-9)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 3 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 3 * (m : ℤ) at h
    exact TriG74.JvalG_ne_zero_i138 hm hn (by omega) hf hg
#check ready138
#print axioms ready138

open TriDI139 in
theorem ready139 : Ready Recs.s139 TriDI139.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (10) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 8 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 8 * (m : ℤ) at h
    exact TriG74.JvalG_ne_zero_i139 hm hn (by omega) hf hg
#check ready139
#print axioms ready139

open TriDI140 in
theorem ready140 : Ready Recs.s140 TriDI140.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (27) + (n : ℤ) * (-16)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 5 * (m : ℤ) at h
    exact TriG74.JvalG_ne_zero_i140 hm hn (by omega) hf hg
#check ready140
#print axioms ready140

open TriDI141 in
theorem ready141 : Ready Recs.s141 TriDI141.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-3) + (n : ℤ) * (2)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact TriG74.JvalG_ne_zero_i141 hm hn (by omega) hf hg
#check ready141
#print axioms ready141

open TriDI142 in
theorem ready142 : Ready Recs.s142 TriDI142.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (21) + (n : ℤ) * (-10)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact TriG84.JvalG_ne_zero_i142 hm hn (by omega) hf hg
#check ready142
#print axioms ready142

open TriDI143 in
theorem ready143 : Ready Recs.s143 TriDI143.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (21) + (n : ℤ) * (-10)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact TriG94.JvalG_ne_zero_i143 hm hn (by omega) hf hg
#check ready143
#print axioms ready143
end JSP773.TriLink
