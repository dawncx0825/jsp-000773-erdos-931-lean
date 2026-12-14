import JSP773.TriD0

/-!
# §5 identity 44 of `src/data/small-identities.json`: `(k, ℓ) = (8, 3)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 1, 2)`, slope range `ρ = 12/5`, main class
`(I, J) = (5, -2)`; 29 certificate rows in 7 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG83.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI044

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 1, t0 := 2, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨0, 0, 0, 2282424871220928000000⟩], [⟨1, 0, 3023526892270076640000, 0⟩], [⟨0, 2, 13338848797600959360000, 0⟩, ⟨4, 0, 0, 81059840025369072000⟩, ⟨2, 0, 3294716986428785568000, 0⟩, ⟨0, 0, 0, 21571410225795612336000⟩], [⟨1, 2, 2884822502425000502400, 0⟩, ⟨5, 0, 5109772613673168000, 0⟩, ⟨3, 0, 0, 241097281905489004800⟩, ⟨1, 0, 0, 2408829792194346595200⟩], [⟨4, 2, 2398343831430130080, 0⟩, ⟨8, 0, 39111455798381820, 0⟩, ⟨2, 2, 0, 26995225355735152320⟩, ⟨6, 0, 0, 839302785459645360⟩, ⟨0, 2, 0, 93948890787081036000⟩, ⟨4, 0, 0, 15115541823113224920⟩, ⟨2, 0, 131806343815593546960, 0⟩, ⟨0, 0, 253645569435873037500, 0⟩], [⟨11, 0, 99857707806045, 0⟩, ⟨1, 4, 2141653378765950000, 0⟩, ⟨5, 2, 0, 159099171604783200⟩, ⟨9, 0, 0, 6775837037065901⟩, ⟨3, 2, 460176447666052800, 0⟩, ⟨7, 0, 142701276959772818, 0⟩, ⟨1, 2, 0, 16713349561023343200⟩, ⟨5, 0, 0, 502917024454446666⟩, ⟨3, 0, 0, 1232716013791989055⟩, ⟨1, 0, 27893117538057135175, 0⟩], [⟨1, 0, 0, 17135708060393498419200⟩]] }

def sideF : SideG := gridSideF cert 8
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 5 (-2) 12 5 = true := by
  decide +kernel
theorem pos : posOKG 12 5 12 5 5 (-2) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 5 (-2) =
    [0, 0, 0, -1320207894301206917321682335470662451200000000, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 12/5`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 5 (-2) 12 5 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 5 (-2)) 5 12 ≠ 0 := by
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

end JSP773.Cert.TriDI044
