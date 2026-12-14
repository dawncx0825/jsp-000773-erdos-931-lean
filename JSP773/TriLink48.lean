import JSP773.DChainRecs
import JSP773.TriG43
import JSP773.TriG53
import JSP773.TriG54
import JSP773.TriG63
import JSP773.TriG73

namespace JSP773.TriLink
open JSP773.DChain JSP773.TriC0 JSP773.TriD JSP773.Cert
/-- The analytic and slope facts for this exact link, without a marks assumption. -/
structure Ready (R : SHead) (c : Cert) : Prop where
  left : sideOK (gridSideF c R.k) = true
  right : sideOK (gridSideG c R.l) = true
  wf : certWFG c = true
  pos : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → (srecLink R).covers m n → 0 < (m : ℤ)*R.I + (n : ℤ)*R.J
  slack : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → (srecLink R).covers m n →
    SlackG c (gridSideF c R.k) (gridSideG c R.l) R.I R.J m n
  jne : ∀ {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {m n : ℕ}, 1 ≤ m → 1 ≤ n →
    (srecLink R).covers m n → ∀ {f g : RatFunc 𝕜}, RF.ordInf f = -(m : ℤ) →
    RF.ordInf g = -(n : ℤ) → JvalG (gridSideF c R.k) (gridSideG c R.l) c f g ≠ 0


open TriDI000 in
theorem ready0 : Ready Recs.s0 TriDI000.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 1 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 14 < 15 * (m : ℤ) at h
    change 0 < (m : ℤ) * (15) + (n : ℤ) * (-14)
    omega
  slack := by
    intro m n hm hn h
    change 1 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 14 < 15 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 1 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 14 < 15 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i000 hm hn (by omega) (by omega) hf hg
#check ready0
#print axioms ready0

open TriDI001 in
theorem ready1 : Ready Recs.s1 TriDI001.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 15 * (m : ℤ) ≤ (n : ℤ) * 14 ∧ (n : ℤ) * 12 < 13 * (m : ℤ) at h
    change 0 < (m : ℤ) * (13) + (n : ℤ) * (-12)
    omega
  slack := by
    intro m n hm hn h
    change 15 * (m : ℤ) ≤ (n : ℤ) * 14 ∧ (n : ℤ) * 12 < 13 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 15 * (m : ℤ) ≤ (n : ℤ) * 14 ∧ (n : ℤ) * 12 < 13 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i001 hm hn (by omega) (by omega) hf hg
#check ready1
#print axioms ready1

open TriDI002 in
theorem ready2 : Ready Recs.s2 TriDI002.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 13 * (m : ℤ) ≤ (n : ℤ) * 12 ∧ (n : ℤ) * 10 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-10)
    omega
  slack := by
    intro m n hm hn h
    change 13 * (m : ℤ) ≤ (n : ℤ) * 12 ∧ (n : ℤ) * 10 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 13 * (m : ℤ) ≤ (n : ℤ) * 12 ∧ (n : ℤ) * 10 < 11 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i002 hm hn (by omega) (by omega) hf hg
#check ready2
#print axioms ready2

open TriDI003 in
theorem ready3 : Ready Recs.s3 TriDI003.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) ≤ (n : ℤ) * 10 ∧ (n : ℤ) * 8 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (9) + (n : ℤ) * (-8)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) ≤ (n : ℤ) * 10 ∧ (n : ℤ) * 8 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) ≤ (n : ℤ) * 10 ∧ (n : ℤ) * 8 < 9 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i003 hm hn (by omega) (by omega) hf hg
#check ready3
#print axioms ready3

open TriDI004 in
theorem ready4 : Ready Recs.s4 TriDI004.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 9 * (m : ℤ) ≤ (n : ℤ) * 8 ∧ (n : ℤ) * 6 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-6)
    omega
  slack := by
    intro m n hm hn h
    change 9 * (m : ℤ) ≤ (n : ℤ) * 8 ∧ (n : ℤ) * 6 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 9 * (m : ℤ) ≤ (n : ℤ) * 8 ∧ (n : ℤ) * 6 < 7 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i004 hm hn (by omega) (by omega) hf hg
#check ready4
#print axioms ready4

open TriDI005 in
theorem ready5 : Ready Recs.s5 TriDI005.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 6 ∧ (n : ℤ) * 5 < 6 * (m : ℤ) at h
    change 0 < (m : ℤ) * (6) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 6 ∧ (n : ℤ) * 5 < 6 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 7 * (m : ℤ) ≤ (n : ℤ) * 6 ∧ (n : ℤ) * 5 < 6 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i005 hm hn (by omega) (by omega) hf hg
#check ready5
#print axioms ready5

open TriDI006 in
theorem ready6 : Ready Recs.s6 TriDI006.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 6 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 4 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change 6 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 4 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 6 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 4 < 5 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i006 hm hn (by omega) (by omega) hf hg
#check ready6
#print axioms ready6

open TriDI007 in
theorem ready7 : Ready Recs.s7 TriDI007.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 4 ∧ (n : ℤ) * 7 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (9) + (n : ℤ) * (-7)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 4 ∧ (n : ℤ) * 7 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) ≤ (n : ℤ) * 4 ∧ (n : ℤ) * 7 < 9 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i007 hm hn (by omega) (by omega) hf hg
#check ready7
#print axioms ready7

open TriDI008 in
theorem ready8 : Ready Recs.s8 TriDI008.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 9 * (m : ℤ) ≤ (n : ℤ) * 7 ∧ (n : ℤ) * 3 < 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (4) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change 9 * (m : ℤ) ≤ (n : ℤ) * 7 ∧ (n : ℤ) * 3 < 4 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 9 * (m : ℤ) ≤ (n : ℤ) * 7 ∧ (n : ℤ) * 3 < 4 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i008 hm hn (by omega) (by omega) hf hg
#check ready8
#print axioms ready8

open TriDI009 in
theorem ready9 : Ready Recs.s9 TriDI009.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 7 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i009 hm hn (by omega) (by omega) hf hg
#check ready9
#print axioms ready9

open TriDI010 in
theorem ready10 : Ready Recs.s10 TriDI010.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 7 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i010 hm hn (by omega) (by omega) hf hg
#check ready10
#print axioms ready10

open TriDI011 in
theorem ready11 : Ready Recs.s11 TriDI011.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 3 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change 3 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 3 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i011 hm hn (by omega) (by omega) hf hg
#check ready11
#print axioms ready11

open TriDI012 in
theorem ready12 : Ready Recs.s12 TriDI012.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (2) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact TriG43.JvalG_ne_zero_i012 hm hn (by omega) (by omega) hf hg
#check ready12
#print axioms ready12

open TriDI013 in
theorem ready13 : Ready Recs.s13 TriDI013.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 5 < 7 * (m : ℤ) at h
    exact TriG53.JvalG_ne_zero_i013 hm hn (by omega) (by omega) hf hg
#check ready13
#print axioms ready13

open TriDI014 in
theorem ready14 : Ready Recs.s14 TriDI014.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-4) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 7 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 3 * (m : ℤ) at h
    exact TriG53.JvalG_ne_zero_i014 hm hn (by omega) (by omega) hf hg
#check ready14
#print axioms ready14

open TriDI015 in
theorem ready15 : Ready Recs.s15 TriDI015.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 3 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 5 < 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (8) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 3 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 5 < 8 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 3 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 5 < 8 * (m : ℤ) at h
    exact TriG53.JvalG_ne_zero_i015 hm hn (by omega) (by omega) hf hg
#check ready15
#print axioms ready15

open TriDI016 in
theorem ready16 : Ready Recs.s16 TriDI016.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 8 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change 8 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 8 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact TriG53.JvalG_ne_zero_i016 hm hn (by omega) (by omega) hf hg
#check ready16
#print axioms ready16

open TriDI017 in
theorem ready17 : Ready Recs.s17 TriDI017.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (2) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact TriG53.JvalG_ne_zero_i017 hm hn (by omega) (by omega) hf hg
#check ready17
#print axioms ready17

open TriDI018 in
theorem ready18 : Ready Recs.s18 TriDI018.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 2 * (m : ℤ) ≤ (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (5) + (n : ℤ) * (-2)
    omega
  slack := by
    intro m n hm hn h
    change 2 * (m : ℤ) ≤ (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 2 * (m : ℤ) ≤ (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact TriG53.JvalG_ne_zero_i018 hm hn (by omega) (by omega) hf hg
#check ready18
#print axioms ready18

open TriDI019 in
theorem ready19 : Ready Recs.s19 TriDI019.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 4 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (2) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 4 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 4 < 7 * (m : ℤ) at h
    exact TriG63.JvalG_ne_zero_i019 hm hn (by omega) (by omega) hf hg
#check ready19
#print axioms ready19

open TriDI020 in
theorem ready20 : Ready Recs.s20 TriDI020.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 4 ∧ (n : ℤ) * 5 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (9) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 7 * (m : ℤ) ≤ (n : ℤ) * 4 ∧ (n : ℤ) * 5 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 7 * (m : ℤ) ≤ (n : ℤ) * 4 ∧ (n : ℤ) * 5 < 9 * (m : ℤ) at h
    exact TriG63.JvalG_ne_zero_i020 hm hn (by omega) (by omega) hf hg
#check ready20
#print axioms ready20

open TriDI021 in
theorem ready21 : Ready Recs.s21 TriDI021.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 9 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (2) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 9 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 9 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 1 < 2 * (m : ℤ) at h
    exact TriG63.JvalG_ne_zero_i021 hm hn (by omega) (by omega) hf hg
#check ready21
#print axioms ready21

open TriDI022 in
theorem ready22 : Ready Recs.s22 TriDI022.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 2 * (m : ℤ) ≤ (n : ℤ) * 1 ∧ (n : ℤ) * 5 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 2 * (m : ℤ) ≤ (n : ℤ) * 1 ∧ (n : ℤ) * 5 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 2 * (m : ℤ) ≤ (n : ℤ) * 1 ∧ (n : ℤ) * 5 < 11 * (m : ℤ) at h
    exact TriG63.JvalG_ne_zero_i022 hm hn (by omega) (by omega) hf hg
#check ready22
#print axioms ready22

open TriDI023 in
theorem ready23 : Ready Recs.s23 TriDI023.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-2) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact TriG63.JvalG_ne_zero_i023 hm hn (by omega) (by omega) hf hg
#check ready23
#print axioms ready23

open TriDI024 in
theorem ready24 : Ready Recs.s24 TriDI024.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (3) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) ≤ (n : ℤ) * 2 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    exact TriG63.JvalG_ne_zero_i024 hm hn (by omega) (by omega) hf hg
#check ready24
#print axioms ready24

open TriDI025 in
theorem ready25 : Ready Recs.s25 TriDI025.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    change 0 < (m : ℤ) * (15) + (n : ℤ) * (-7)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 2 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i025 hm hn (by omega) hf hg
#check ready25
#print axioms ready25

open TriDI026 in
theorem ready26 : Ready Recs.s26 TriDI026.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 2 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 8 < 17 * (m : ℤ) at h
    change 0 < (m : ℤ) * (17) + (n : ℤ) * (-8)
    omega
  slack := by
    intro m n hm hn h
    change 2 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 8 < 17 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 2 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 8 < 17 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i026 hm hn (by omega) (by omega) hf hg
#check ready26
#print axioms ready26

open TriDI027 in
theorem ready27 : Ready Recs.s27 TriDI027.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 8 = 17 * (m : ℤ) at h
    change 0 < (m : ℤ) * (15) + (n : ℤ) * (-7)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 8 = 17 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 8 = 17 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i027 hm hn (by omega) hf hg
#check ready27
#print axioms ready27

open TriDI028 in
theorem ready28 : Ready Recs.s28 TriDI028.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 17 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 7 < 15 * (m : ℤ) at h
    change 0 < (m : ℤ) * (15) + (n : ℤ) * (-7)
    omega
  slack := by
    intro m n hm hn h
    change 17 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 7 < 15 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 17 * (m : ℤ) < (n : ℤ) * 8 ∧ (n : ℤ) * 7 < 15 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i028 hm hn (by omega) (by omega) hf hg
#check ready28
#print axioms ready28

open TriDI029 in
theorem ready29 : Ready Recs.s29 TriDI029.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 7 = 15 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-2) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 7 = 15 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 7 = 15 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i029 hm hn (by omega) hf hg
#check ready29
#print axioms ready29

open TriDI030 in
theorem ready30 : Ready Recs.s30 TriDI030.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 15 * (m : ℤ) < (n : ℤ) * 7 ∧ (n : ℤ) * 5 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-2) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 15 * (m : ℤ) < (n : ℤ) * 7 ∧ (n : ℤ) * 5 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 15 * (m : ℤ) < (n : ℤ) * 7 ∧ (n : ℤ) * 5 < 11 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i030 hm hn (by omega) (by omega) hf hg
#check ready30
#print axioms ready30

open TriDI031 in
theorem ready31 : Ready Recs.s31 TriDI031.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (9) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 5 = 11 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 5 = 11 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i031 hm hn (by omega) hf hg
#check ready31
#print axioms ready31

open TriDI032 in
theorem ready32 : Ready Recs.s32 TriDI032.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 4 < 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (9) + (n : ℤ) * (-4)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 4 < 9 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) < (n : ℤ) * 5 ∧ (n : ℤ) * 4 < 9 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i032 hm hn (by omega) (by omega) hf hg
#check ready32
#print axioms ready32

open TriDI033 in
theorem ready33 : Ready Recs.s33 TriDI033.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 9 * (m : ℤ) at h
    change 0 < (m : ℤ) * (25) + (n : ℤ) * (-11)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 4 = 9 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 4 = 9 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i033 hm hn (by omega) hf hg
#check ready33
#print axioms ready33

open TriDI034 in
theorem ready34 : Ready Recs.s34 TriDI034.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 3 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (7) + (n : ℤ) * (-3)
    omega
  slack := by
    intro m n hm hn h
    change 9 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 3 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 9 * (m : ℤ) < (n : ℤ) * 4 ∧ (n : ℤ) * 3 < 7 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i034 hm hn (by omega) (by omega) hf hg
#check ready34
#print axioms ready34

open TriDI035 in
theorem ready35 : Ready Recs.s35 TriDI035.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (12) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 7 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 7 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i035 hm hn (by omega) hf hg
#check ready35
#print axioms ready35

open TriDI036 in
theorem ready36 : Ready Recs.s36 TriDI036.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 7 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-7) + (n : ℤ) * (3)
    omega
  slack := by
    intro m n hm hn h
    change 7 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 7 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 2 < 5 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i036 hm hn (by omega) (by omega) hf hg
#check ready36
#print axioms ready36

open TriDI037 in
theorem ready37 : Ready Recs.s37 TriDI037.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (13) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 2 = 5 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 2 = 5 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i037 hm hn (by omega) hf hg
#check ready37
#print axioms ready37

open TriDI038 in
theorem ready38 : Ready Recs.s38 TriDI038.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (3) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 5 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 8 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 5 * (m : ℤ) < (n : ℤ) * 2 ∧ (n : ℤ) * 3 < 8 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i038 hm hn (by omega) (by omega) hf hg
#check ready38
#print axioms ready38

open TriDI039 in
theorem ready39 : Ready Recs.s39 TriDI039.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-13) + (n : ℤ) * (5)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 3 = 8 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 3 = 8 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i039 hm hn (by omega) hf hg
#check ready39
#print axioms ready39

open TriDI040 in
theorem ready40 : Ready Recs.s40 TriDI040.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 8 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (3) + (n : ℤ) * (-1)
    omega
  slack := by
    intro m n hm hn h
    change 8 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 8 * (m : ℤ) < (n : ℤ) * 3 ∧ (n : ℤ) * 1 < 3 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i040 hm hn (by omega) (by omega) hf hg
#check ready40
#print axioms ready40

open TriDI041 in
theorem ready41 : Ready Recs.s41 TriDI041.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-11) + (n : ℤ) * (4)
    omega
  slack := by
    intro m n hm hn h
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact slackG_of_ptSlackOKG certWF ptSlack hm (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change (n : ℤ) * 1 = 3 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i041 hm hn (by omega) hf hg
#check ready41
#print axioms ready41

open TriDI042 in
theorem ready42 : Ready Recs.s42 TriDI042.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-3) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 3 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 2 < 7 * (m : ℤ) at h
    exact TriG73.JvalG_ne_zero_i042 hm hn (by omega) (by omega) hf hg
#check ready42
#print axioms ready42

open TriDI121 in
theorem ready121 : Ready Recs.s121 TriDI121.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 1 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 10 < 11 * (m : ℤ) at h
    change 0 < (m : ℤ) * (11) + (n : ℤ) * (-10)
    omega
  slack := by
    intro m n hm hn h
    change 1 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 10 < 11 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 1 * (m : ℤ) < (n : ℤ) * 1 ∧ (n : ℤ) * 10 < 11 * (m : ℤ) at h
    exact TriG54.JvalG_ne_zero_i121 hm hn (by omega) (by omega) hf hg
#check ready121
#print axioms ready121

open TriDI122 in
theorem ready122 : Ready Recs.s122 TriDI122.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 11 * (m : ℤ) ≤ (n : ℤ) * 10 ∧ (n : ℤ) * 7 < 8 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-2) + (n : ℤ) * (2)
    omega
  slack := by
    intro m n hm hn h
    change 11 * (m : ℤ) ≤ (n : ℤ) * 10 ∧ (n : ℤ) * 7 < 8 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 11 * (m : ℤ) ≤ (n : ℤ) * 10 ∧ (n : ℤ) * 7 < 8 * (m : ℤ) at h
    exact TriG54.JvalG_ne_zero_i122 hm hn (by omega) (by omega) hf hg
#check ready122
#print axioms ready122

open TriDI123 in
theorem ready123 : Ready Recs.s123 TriDI123.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 8 * (m : ℤ) ≤ (n : ℤ) * 7 ∧ (n : ℤ) * 5 < 6 * (m : ℤ) at h
    change 0 < (m : ℤ) * (6) + (n : ℤ) * (-5)
    omega
  slack := by
    intro m n hm hn h
    change 8 * (m : ℤ) ≤ (n : ℤ) * 7 ∧ (n : ℤ) * 5 < 6 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 8 * (m : ℤ) ≤ (n : ℤ) * 7 ∧ (n : ℤ) * 5 < 6 * (m : ℤ) at h
    exact TriG54.JvalG_ne_zero_i123 hm hn (by omega) (by omega) hf hg
#check ready123
#print axioms ready123

open TriDI124 in
theorem ready124 : Ready Recs.s124 TriDI124.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 6 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 4 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-7) + (n : ℤ) * (6)
    omega
  slack := by
    intro m n hm hn h
    change 6 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 4 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 6 * (m : ℤ) ≤ (n : ℤ) * 5 ∧ (n : ℤ) * 3 < 4 * (m : ℤ) at h
    exact TriG54.JvalG_ne_zero_i124 hm hn (by omega) (by omega) hf hg
#check ready124
#print axioms ready124

open TriDI125 in
theorem ready125 : Ready Recs.s125 TriDI125.cert where
  left := sideOK_F
  right := sideOK_G
  wf := certWF
  pos := by
    intro m n hm hn h
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    change 0 < (m : ℤ) * (-1) + (n : ℤ) * (1)
    omega
  slack := by
    intro m n hm hn h
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact slackG_of_slackOKG certWF slack hm (by omega) (by omega)
  jne := by
    intro 𝕜 _ _ m n hm hn h f g hf hg
    change 4 * (m : ℤ) ≤ (n : ℤ) * 3 ∧ (n : ℤ) * 3 < 5 * (m : ℤ) at h
    exact TriG54.JvalG_ne_zero_i125 hm hn (by omega) (by omega) hf hg
#check ready125
#print axioms ready125
end JSP773.TriLink
