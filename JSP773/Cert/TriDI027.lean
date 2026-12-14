import JSP773.TriD0

/-!
# §5 identity 27 of `src/data/small-identities.json`: `(k, ℓ) = (7, 3)`

`w = 7`, `o = 2`, `(x, y, s, t) = (2, 2, 3, 3)`, slope range `ρ = 17/8`, main class
`(I, J) = (15, -7)`; 53 certificate rows in 10 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG73.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI027

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 7, o := 2, s := 3, t0 := 3, A := 2, B := 2,
    shF := [1, 8], shG := [64, 512],
    jets := [⟨1, 6, [⟨[1], [1, 1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 5, [⟨[1, 1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 4, [⟨[1, 1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨4, 3, [⟨[1, 1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨5, 2, [⟨[1, 1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨6, 1, [⟨[1, 1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨7, 0, [⟨[1, 1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [2, 1, 1], 1, 0⟩, ⟨[2, 1, 1], [1, 1, 1], 0, 1⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [2, 1], 1, 0⟩, ⟨[2, 1, 1, 1], [1, 1], 0, 1⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨0, 0, 289261998580516362878976000000, 0⟩], [⟨2, 0, 164151331638191579466547200000, 0⟩, ⟨0, 0, 0, 5787646665326847314096947200000⟩], [⟨0, 2, 0, 455288138684348453121024000000⟩, ⟨4, 0, 9298896269427520646929920000, 0⟩, ⟨2, 0, 0, 590018305908304821380106240000⟩, ⟨0, 0, 7760897009916863321581240320000, 0⟩], [⟨2, 2, 34484976075460183887168000000, 0⟩, ⟨6, 0, 0, 654537138479437101954912000⟩, ⟨0, 2, 0, 541500708023087877245491200000⟩, ⟨4, 0, 38572044611675286184978176000, 0⟩, ⟨2, 0, 0, 590594245342671721755926016000⟩, ⟨0, 0, 2582186911738178572579479552000, 0⟩], [⟨0, 4, 881427616559364728448000000, 0⟩, ⟨4, 2, 0, 136768881120434207104320000⟩, ⟨8, 0, 0, 7541365806455367219480000⟩, ⟨2, 2, 3011472039078816498190080000, 0⟩, ⟨6, 0, 499070411074541468943648000, 0⟩, ⟨0, 2, 30963411038435250653706240000, 0⟩, ⟨4, 0, 0, 7458171634097445475396224000⟩, ⟨2, 0, 31263618734173801412504064000, 0⟩, ⟨0, 0, 0, 137752507500916389125419008000⟩], [⟨6, 2, 0, 14310100235644791426576000⟩, ⟨10, 0, 122969839804054994891700, 0⟩, ⟨0, 4, 0, 528856569935618837068800000⟩, ⟨4, 2, 414048100841271896797728000, 0⟩, ⟨8, 0, 0, 11843671998814098210734400⟩, ⟨2, 2, 0, 2669951271059792768636928000⟩, ⟨6, 0, 264966231840035589382377600, 0⟩, ⟨0, 2, 8340428909499715483070976000, 0⟩, ⟨4, 0, 0, 2358605447310814710588518400⟩, ⟨2, 0, 11019718177127791585157145600, 0⟩, ⟨0, 0, 0, 28450655524188722418237849600⟩], [⟨12, 0, 9329908697944963986137, 0⟩, ⟨2, 4, 0, 11997209225391353248320000⟩, ⟨6, 2, 248119720994618065756800, 0⟩, ⟨10, 0, 0, 569489433079573241049612⟩, ⟨0, 4, 79328485490342825560320000, 0⟩, ⟨4, 2, 0, 1405232763690364417670400⟩, ⟨8, 0, 11433919859348538202570080, 0⟩, ⟨2, 2, 79534010369189816277350400, 0⟩, ⟨6, 0, 0, 93661563973616150166784640⟩, ⟨0, 2, 0, 589028183985388593183436800⟩, ⟨4, 0, 302733936955161466285466880, 0⟩, ⟨2, 0, 0, 375329127721222152412572672⟩, ⟨0, 0, 921901219352859185118461952, 0⟩], [⟨0, 0, 628233252239941383684096000000, 0⟩], [⟨2, 0, 5841800262487222664601600000, 0⟩, ⟨0, 0, 0, 44759070875664278964633600000⟩], [⟨0, 2, 5980919077720709821440000000, 0⟩, ⟨4, 0, 0, 1204951046779722048952320000⟩, ⟨2, 0, 23435136631153515071139840000, 0⟩, ⟨0, 0, 0, 99751029219706727049707520000⟩]] }

def sideF : SideG := gridSideF cert 7
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 15 (-7) 17 8 = true := by
  decide +kernel
theorem pos : posOKG 17 8 17 8 15 (-7) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 15 (-7) =
    [20744129890730011090713929531590529317821742684569600000000, -5223191916105712649735304878329828124888483758080000000000, -41134030889652360201587530265864021785706496000000000000, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 17/8`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 15 (-7) 17 8 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 15 (-7)) 8 17 ≠ 0 := by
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

end JSP773.Cert.TriDI027
