import JSP773.TriD0

/-!
# §5 identity 43 of `src/data/small-identities.json`: `(k, ℓ) = (8, 3)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 1, 2)`, slope range `ρ = 7/3`, main class
`(I, J) = (5, -2)`; 29 certificate rows in 7 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG83.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI043

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 1, t0 := 2, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [2, 1], 1, 0⟩, ⟨[2, 1, 1], [1, 1], 0, 1⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨1, 0, 10368926840724480000, 0⟩], [⟨0, 2, 56683012429975680000, 0⟩, ⟨4, 0, 0, 378349708367064000⟩, ⟨2, 0, 14889379375097136000, 0⟩, ⟨0, 0, 0, 88815692952429912000⟩], [⟨1, 2, 12552842571530284800, 0⟩, ⟨5, 0, 25735158794268000, 0⟩, ⟨3, 0, 0, 1091964257558193600⟩, ⟨1, 0, 0, 11125003763725034400⟩], [⟨4, 2, 11711773900053360, 0⟩, ⟨8, 0, 190679803325340, 0⟩, ⟨2, 2, 0, 151491219426217440⟩, ⟨6, 0, 0, 4509983087314320⟩, ⟨0, 2, 0, 337837937167962000⟩, ⟨4, 0, 0, 57883923563685240⟩, ⟨2, 0, 591206002673494320, 0⟩, ⟨0, 0, 976692006430717500, 0⟩], [⟨11, 0, 483463227765, 0⟩, ⟨1, 4, 8950906676376000, 0⟩, ⟨5, 2, 0, 680325461789400⟩, ⟨9, 0, 0, 34217182057387⟩, ⟨3, 2, 1747336470591600, 0⟩, ⟨7, 0, 762633491969146, 0⟩, ⟨1, 2, 0, 70597324679477400⟩, ⟨5, 0, 0, 3833246140208382⟩, ⟨3, 0, 1898277120040945, 0⟩, ⟨1, 0, 113078895606209225, 0⟩], [⟨0, 0, 8694951890365440000, 0⟩], [⟨1, 0, 0, 75220648117732454400⟩]] }

def sideF : SideG := gridSideF cert 8
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 5 (-2) 7 3 = true := by
  decide +kernel
theorem pos : posOKG 7 3 7 3 5 (-2) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 5 (-2) =
    [0, 0, -753007344401223312343498205901619200000000, -5395036374069464517525921516119654400000000, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 7/3`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 5 (-2) 7 3 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 5 (-2)) 3 7 ≠ 0 := by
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

end JSP773.Cert.TriDI043
