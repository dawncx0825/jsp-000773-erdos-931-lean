import JSP773.TriD0

/-!
# §5 identity 130 of `src/data/small-identities.json`: `(k, ℓ) = (6, 4)`

`w = 5`, `o = 2`, `(x, y, s, t) = (1, 2, 1, 1)`, slope range `ρ = 11/8`, main class
`(I, J) = (7, -5)`; 31 certificate rows in 8 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG64.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI130

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 5, o := 2, s := 1, t0 := 1, A := 1, B := 2,
    shF := [1, 6], shG := [36, 216],
    jets := [⟨0, 5, [⟨[], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨5, 0, [⟨[1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨1, 3, [⟨[1], [2, 1, 1], 1, 0⟩, ⟨[2], [1, 1, 1], 0, 1⟩]⟩, ⟨3, 1, [⟨[1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨3, 0, 39904854455268202064866454400000, 0⟩, ⟨1, 0, 394160334960415842219166416000000, 0⟩], [⟨0, 3, 0, 87675006308307958621496240000000⟩, ⟨2, 1, 650623185749932641376961779200000, 0⟩, ⟨0, 1, 0, 8101470513554198734226617536640000⟩], [⟨5, 0, 1302333880889175543589175100000, 0⟩, ⟨1, 2, 1769190767516844375586711801728000, 0⟩, ⟨3, 0, 0, 525792366756840423694949627400000⟩, ⟨1, 0, 0, 292401005639846627563583808180000⟩], [⟨2, 3, 0, 35309203118376880991113697048400⟩, ⟨4, 1, 0, 82184748284676573352000347240000⟩, ⟨0, 3, 0, 194242076384526296857075489998000⟩, ⟨2, 1, 1331093508825729133728846590058000, 0⟩, ⟨0, 1, 0, 842207800260268259413214273410000⟩], [⟨7, 0, 1573558419101398358412336686445, 0⟩, ⟨1, 4, 54496100801085865319369243626800, 0⟩, ⟨3, 2, 0, 43177656002333355238195214764800⟩, ⟨5, 0, 0, 22211175015877632124310294630775⟩, ⟨1, 2, 0, 378370800117050800696858157388000⟩, ⟨3, 0, 294396375146624800570360629990375, 0⟩, ⟨1, 0, 0, 365426057930010047342342289934125⟩], [⟨6, 1, 0, 181817591212976787292142452800⟩, ⟨0, 5, 0, 2904274613157265010895978940000⟩, ⟨2, 3, 12231387600157879846006181842800, 0⟩, ⟨4, 1, 2846082017120464350078981172224, 0⟩, ⟨0, 3, 24372731358421083009864275810000, 0⟩, ⟨2, 1, 0, 130473977911457295315195253518960⟩, ⟨0, 1, 28379403460201095022039216418000, 0⟩], [⟨0, 0, 79539293572578031208455102137600000, 0⟩], [⟨2, 0, 0, 1316864365953228996976078708089600⟩, ⟨0, 0, 0, 603156896372920698835524811488000⟩]] }

def sideF : SideG := gridSideF cert 6
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 7 (-5) 11 8 = true := by
  decide +kernel
theorem pos : posOKG 11 8 11 8 7 (-5) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 7 (-5) =
    [0, -4118214677030544014243684633706297475203072000000, 1841253376306073467308124953042658976071680000000, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 11/8`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 7 (-5) 11 8 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 7 (-5)) 8 11 ≠ 0 := by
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

end JSP773.Cert.TriDI130
