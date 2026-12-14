import JSP773.TriD0

/-!
# §5 identity 137 of `src/data/small-identities.json`: `(k, ℓ) = (6, 4)`

`w = 5`, `o = 2`, `(x, y, s, t) = (2, 1, 0, 1)`, slope range `ρ ∈ (9/5, 2)`, main class
`(I, J) = (2, -1)`; 31 certificate rows in 8 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG64.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI137

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 5, o := 2, s := 0, t0 := 1, A := 2, B := 1,
    shF := [1, 6], shG := [36, 216],
    jets := [⟨0, 5, [⟨[], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨5, 0, [⟨[1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨1, 3, [⟨[1], [2, 1, 1], 1, 0⟩, ⟨[2], [1, 1, 1], 0, 1⟩]⟩, ⟨3, 1, [⟨[1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨4, 2, 0, 267930496405428044976574807605000⟩, ⟨0, 4, 0, 1935411929677118350944153504200000⟩, ⟨6, 0, 7032174410288237703506434850625, 0⟩, ⟨2, 2, 6820066427979620356272315991050000, 0⟩, ⟨4, 0, 656959230201819109432828136648625, 0⟩, ⟨0, 2, 5504821918995667091509444026555000, 0⟩, ⟨2, 0, 0, 25635085291663964442970276407193125⟩, ⟨0, 0, 112236861036694599016126996837093875, 0⟩], [⟨5, 1, 320880011041946388396018577532400, 0⟩, ⟨1, 3, 3321382868805105395498935791840000, 0⟩, ⟨3, 1, 0, 11280150043039329052943811846924000⟩, ⟨1, 1, 73991285333962948377626164459311600, 0⟩], [⟨6, 0, 0, 114761299074072633670277322969075⟩, ⟨2, 2, 0, 1206455175882773798782690947636000⟩, ⟨4, 0, 3567463563737576393166985961860125, 0⟩, ⟨0, 2, 2001405128097166792955142384420000, 0⟩, ⟨2, 0, 0, 20026506951631402045899443863999425⟩, ⟨0, 0, 14087687793149033720838218814564375, 0⟩], [⟨1, 3, 0, 364183374132107388188608477651200⟩, ⟨3, 1, 0, 61784637193966658667403393324800⟩, ⟨1, 1, 0, 3410572620251482315399287131904000⟩], [⟨6, 0, 30914800369700358704569852870665, 0⟩, ⟨2, 2, 0, 86586770004075345598957796378400⟩, ⟨4, 0, 0, 565896230242538201399325074773995⟩, ⟨0, 2, 263332295728345741099055297220000, 0⟩, ⟨2, 0, 2625261687786610067798091909259035, 0⟩, ⟨0, 0, 0, 2235305231696364231990284201885625⟩], [⟨3, 1, 7645557711766847674553948980224, 0⟩, ⟨1, 1, 686402867554796727640447027200, 0⟩], [⟨1, 0, 0, 1910334234381699676131281911680000⟩], [⟨1, 0, 0, 13277579583221052405784552600588800⟩]] }

def sideF : SideG := gridSideF cert 6
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem slack : slackOKG cert sideF sideG' 9 5 2 1 2 (-1) = true := by decide +kernel
theorem pos : posOKGopen 9 5 2 1 2 (-1) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 2 (-1) =
    [0, -60370433054786844681482964016666619940962304000000, 18692758518437155866359157180665036758056960000000, 0, 0, 0] := by
  decide +kernel
theorem noroot : norootOKG cert sideF sideG' 9 5 2 1 2 (-1) = true := by
  decide +kernel

#print axioms sideOK_F
#print axioms sideOK_G
#print axioms certWF
#print axioms desc
#print axioms slack
#print axioms pos
#print axioms classPolyG_eq
#print axioms noroot

end JSP773.Cert.TriDI137
