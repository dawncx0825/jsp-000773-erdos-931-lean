import JSP773.TriD0

/-!
# §5 identity 138 of `src/data/small-identities.json`: `(k, ℓ) = (7, 4)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 2, 1)`, slope range `ρ = 3/2`, main class
`(I, J) = (14, -9)`; 32 certificate rows in 7 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG74.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI138

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 2, t0 := 1, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨0, 0, 0, 76639939879418228736000000⟩], [⟨0, 1, 248665908995029481472000000, 0⟩], [⟨4, 0, 343356973350405292656000, 0⟩, ⟨0, 2, 0, 212940689319804103495680000⟩, ⟨2, 0, 0, 468043616587314946752000⟩, ⟨0, 0, 198510012629670508849152000, 0⟩], [⟨2, 3, 1541385580417086613664000, 0⟩, ⟨4, 1, 0, 884704617597188794336000⟩, ⟨0, 3, 0, 11106577105806183535616000⟩, ⟨2, 1, 0, 5114891403133479278214400⟩, ⟨0, 1, 66461604846182540636160000, 0⟩], [⟨2, 4, 214536297841843288460800, 0⟩, ⟨8, 0, 1218317465368103101750, 0⟩, ⟨4, 2, 152712954796088591552480, 0⟩, ⟨0, 4, 0, 839782413758815722060800⟩, ⟨6, 0, 0, 97391616744401174760600⟩, ⟨2, 2, 0, 1691274313207404410549120⟩, ⟨4, 0, 1469268102899706708894400, 0⟩, ⟨0, 2, 8576796722946315840880640, 0⟩, ⟨2, 0, 0, 9374351385002533973433600⟩, ⟨0, 0, 2973238220967049466956800, 0⟩], [⟨8, 1, 1005564229499034132725, 0⟩, ⟨4, 3, 0, 14899673915832526426816⟩, ⟨0, 5, 22693238771144856288000, 0⟩, ⟨6, 1, 0, 32518581099303685275400⟩, ⟨2, 3, 42384337992661183090432, 0⟩, ⟨4, 1, 378831229659973916042000, 0⟩, ⟨0, 3, 0, 255585784931380889903616⟩, ⟨2, 1, 0, 794924266473188505875200⟩, ⟨0, 1, 413531805832422558048000, 0⟩], [⟨2, 0, 36559795323912030170112000, 0⟩, ⟨0, 0, 0, 208426221755901011487744000⟩]] }

def sideF : SideG := gridSideF cert 7
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 14 (-9) 3 2 = true := by
  decide +kernel
theorem pos : posOKG 3 2 3 2 14 (-9) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 14 (-9) =
    [6931338919153286627951749065526213531926528000000000, -1540411910028544864191752265871541840275046400000000, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 3/2`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := [(8, (-5))]

theorem ends : endsOKG cert sideF sideG' 14 (-9) 3 2 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 14 (-9)) 2 3 ≠ 0 := by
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

end JSP773.Cert.TriDI138
