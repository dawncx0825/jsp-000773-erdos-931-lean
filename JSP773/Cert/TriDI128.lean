import JSP773.TriD0

/-!
# §5 identity 128 of `src/data/small-identities.json`: `(k, ℓ) = (6, 4)`

`w = 5`, `o = 2`, `(x, y, s, t) = (1, 2, 1, 0)`, slope range `ρ = 19/14`, main class
`(I, J) = (11, -8)`; 31 certificate rows in 8 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG64.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI128

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 5, o := 2, s := 1, t0 := 0, A := 1, B := 2,
    shF := [1, 6], shG := [36, 216],
    jets := [⟨0, 5, [⟨[], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨5, 0, [⟨[1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨2, 2, [⟨[1, 1], [2, 1], 1, 0⟩, ⟨[2, 1], [1, 1], 0, 1⟩]⟩, ⟨3, 1, [⟨[1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨1, 1, 17569266950230529450112000000, 0⟩], [⟨4, 0, 0, 474694455555560415357750000⟩, ⟨0, 2, 0, 104999020942938077187807680000⟩, ⟨2, 0, 0, 25632235317348196535970300000⟩, ⟨0, 0, 976440156810230515923398130000, 0⟩], [⟨1, 3, 0, 7646287277151718533281408000⟩, ⟨3, 1, 0, 20658139356192024020058080000⟩, ⟨1, 1, 290802893975988165271409760000, 0⟩], [⟨6, 0, 359169647288897757193416825, 0⟩, ⟨0, 4, 5324337694540174070593312000, 0⟩, ⟨2, 2, 26050422537891718250131568400, 0⟩, ⟨4, 0, 0, 10832810052024545844240160375⟩, ⟨0, 2, 0, 170066541177681056583594010000⟩, ⟨2, 0, 32402597348118856717166447875, 0⟩, ⟨0, 0, 0, 103795104994430767675028149125⟩], [⟨3, 3, 0, 1341732705012176140626429320⟩, ⟨5, 1, 525506355575786809060374600, 0⟩, ⟨1, 3, 19077016142859764157009189000, 0⟩, ⟨3, 1, 3401784504974533561521003800, 0⟩, ⟨1, 1, 0, 119737834452869683809789525600⟩], [⟨2, 4, 304696409629669579870434345, 0⟩, ⟨4, 2, 0, 207912519139940464996178806⟩, ⟨6, 0, 0, 234054889111826358501798180⟩, ⟨0, 4, 0, 1079105835537445875682373625⟩, ⟨2, 2, 0, 1758804554659856781539886830⟩, ⟨4, 0, 5531559026624659462866630070, 0⟩, ⟨0, 2, 10337020107987600871754266500, 0⟩, ⟨2, 0, 0, 22454214295481328987716660095⟩, ⟨0, 0, 271396980589552302297076125, 0⟩], [⟨1, 0, 0, 834083266267669065061742592000⟩], [⟨0, 1, 0, 104729535089194604461029504000⟩]] }

def sideF : SideG := gridSideF cert 6
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 11 (-8) 19 14 = true := by
  decide +kernel
theorem pos : posOKG 19 14 19 14 11 (-8) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 11 (-8) =
    [0, 1680402762461065882566034373382349258752000000, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 19/14`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 11 (-8) 19 14 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 11 (-8)) 14 19 ≠ 0 := by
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

end JSP773.Cert.TriDI128
