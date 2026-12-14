import JSP773.TriD0

/-!
# §5 identity 86 of `src/data/small-identities.json`: `(k, ℓ) = (11, 3)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 3, 2)`, slope range `ρ = 11/3`, main class
`(I, J) = (15, -4)`; 38 certificate rows in 7 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG113.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI086

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 3, t0 := 2, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨0, 0, 0, 321874770386649439655306966523149549568000000000⟩], [⟨2, 0, 0, 14667892428271699672223004899384550359040000000⟩, ⟨0, 0, 787719256354202869453469735719785285550080000000, 0⟩], [⟨6, 0, 21124940389094711535520770493304630353920000, 0⟩, ⟨4, 0, 0, 4414466382146731547844206347963488087244800000⟩, ⟨2, 0, 294673145955816319131382200067981005011681280000, 0⟩, ⟨0, 0, 0, 5654775074636761520299555552736600333117030400000⟩], [⟨2, 2, 1469001181138038955546243317290803066306560000, 0⟩, ⟨8, 0, 50791639511919892153858967472490094400000, 0⟩, ⟨0, 2, 0, 145148904128080619206315405436368242553651200000⟩, ⟨6, 0, 0, 1933535626854659783468501156601597964800000⟩, ⟨4, 0, 0, 365103151611743008194736464828092713651200000⟩, ⟨2, 0, 17374492432127208196361408889573797371084800000, 0⟩, ⟨0, 0, 7778285056699211670441745647763612355788800000, 0⟩], [⟨12, 0, 0, 31784245622094513370392608174089014600⟩, ⟨4, 2, 132720475379274252926973235271231078400000, 0⟩, ⟨10, 0, 6888079820957988664473037550504455464000, 0⟩, ⟨2, 2, 0, 50356413832843031454739105805932373606400000⟩, ⟨8, 0, 0, 541112152996253388786757822690552641139200⟩, ⟨0, 2, 783636718692334701222928239300676406476800000, 0⟩, ⟨6, 0, 18605699393507236490140808976287719193472000, 0⟩, ⟨4, 0, 0, 272637438696985513463810633785426234591795200⟩, ⟨2, 0, 1437854597281001845676692603222529791868928000, 0⟩, ⟨0, 0, 0, 1799141464687556843634926216810719759564800000⟩], [⟨14, 0, 0, 6895076006866996696100226089054553⟩, ⟨6, 2, 1110299630379216703841922032533303296000, 0⟩, ⟨12, 0, 1630575171955575301651816716419953200, 0⟩, ⟨4, 2, 4145044735720518170833007985733425561600, 0⟩, ⟨10, 0, 0, 159002680191290841543296792812197966304⟩, ⟨2, 2, 224975596564395662148091062409937485824000, 0⟩, ⟨8, 0, 7916657640400120652579315918542413858560, 0⟩, ⟨0, 2, 0, 661712316911885092737522763445207040000000⟩, ⟨6, 0, 0, 203546313976050059519682564781726765658368⟩, ⟨4, 0, 2366745162906644131480297742465970777456640, 0⟩, ⟨2, 0, 0, 11885646133979553941575753976666226409472000⟩, ⟨0, 0, 16612701604619073710033107740986893926400000, 0⟩], [⟨2, 0, 514335118804226951833943053402641351966720000, 0⟩, ⟨0, 0, 407164222345837095847853542186607744188416000000, 0⟩]] }

def sideF : SideG := gridSideF cert 11
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 15 (-4) 11 3 = true := by
  decide +kernel
theorem pos : posOKG 11 3 11 3 15 (-4) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 15 (-4) =
    [0, -124054459020923950753890908573063835611200667808554045284846520736190845419520000000000000, 11776181368302528131108609879455169903085591565742515546885445502805412413440000000000000, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 11/3`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 15 (-4) 11 3 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 15 (-4)) 3 11 ≠ 0 := by
  rw [classPolyG_eq]; decide +kernel

#print axioms sideOK_F
#print axioms sideOK_G
#print axioms certWF
#print axioms desc
#print axioms ptSlack
#print axioms pos
#print axioms classPolyG_eq
#print axioms ends
#print axioms main_ne

end JSP773.Cert.TriDI086
