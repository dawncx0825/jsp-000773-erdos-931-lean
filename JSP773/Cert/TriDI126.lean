import JSP773.TriD0

/-!
# §5 identity 126 of `src/data/small-identities.json`: `(k, ℓ) = (6, 4)`

`w = 6`, `o = 2`, `(x, y, s, t) = (1, 3, 0, 1)`, slope range `ρ = 5/4`, main class
`(I, J) = (4, -3)`; 31 certificate rows in 8 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG64.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI126

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 0, t0 := 1, A := 1, B := 3,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [2, 1, 1], 1, 0⟩, ⟨[2, 1], [1, 1, 1], 0, 1⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨1, 0, 0, 700737861637813332480000000⟩], [⟨0, 3, 4507997115181890399910400000, 0⟩, ⟨2, 1, 0, 1021497586173787614729600000⟩, ⟨0, 1, 3695198327106362661567360000, 0⟩], [⟨1, 2, 0, 1829225847685644132584832000⟩, ⟨3, 0, 0, 244285420968517185906000000⟩, ⟨1, 0, 4811799638803147236484560000, 0⟩], [⟨2, 3, 0, 11339177414466866602532400⟩, ⟨4, 1, 80754787457598734103120000, 0⟩, ⟨0, 3, 0, 1220659771771027909018082000⟩, ⟨2, 1, 0, 1280204967623276573802090000⟩, ⟨0, 1, 6870484699449356518046010000, 0⟩], [⟨7, 0, 0, 2305504070393284363885005⟩, ⟨1, 4, 0, 80398459443035445172174800⟩, ⟨3, 2, 0, 25219551693734603282985600⟩, ⟨5, 0, 106914648615156762355438575, 0⟩, ⟨1, 2, 886932194002995808858788000, 0⟩, ⟨3, 0, 0, 1121033009166028274117857335⟩, ⟨1, 0, 2175965928782629756093789125, 0⟩], [⟨2, 5, 0, 2060979070013512818335040⟩, ⟨4, 3, 2010362165363934279561090, 0⟩, ⟨6, 1, 0, 1097303958037480366320⟩, ⟨0, 5, 10074505926123716145756000, 0⟩, ⟨2, 3, 0, 468041291376927026406900⟩, ⟨4, 1, 0, 20277079977902609792676186⟩, ⟨0, 3, 0, 109562560202301468101388750⟩, ⟨2, 1, 187889284088299969484906100, 0⟩, ⟨0, 1, 129198518820921163444149750, 0⟩], [⟨0, 0, 0, 12683709879387305535840000000⟩], [⟨2, 0, 1449852077841159790351180800, 0⟩, ⟨0, 0, 0, 8180623058174173608332352000⟩]] }

def sideF : SideG := gridSideF cert 6
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 4 (-3) 5 4 = true := by
  decide +kernel
theorem pos : posOKG 5 4 5 4 4 (-3) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 4 (-3) =
    [0, 0, 0, 74462045327508945239663574830284800000000000, 209387002567666534375938462973742284800000000, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 5/4`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 4 (-3) 5 4 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 4 (-3)) 4 5 ≠ 0 := by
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

end JSP773.Cert.TriDI126
