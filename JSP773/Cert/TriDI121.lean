import JSP773.TriD0

/-!
# §5 identity 121 of `src/data/small-identities.json`: `(k, ℓ) = (5, 4)`

`w = 5`, `o = 2`, `(x, y, s, t) = (1, 2, 1, 0)`, slope range `ρ ∈ (1, 11/10)`, main class
`(I, J) = (11, -10)`; 28 certificate rows in 8 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG54.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI121

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 5, o := 2, s := 1, t0 := 0, A := 1, B := 2,
    shF := [1, 6], shG := [36, 216],
    jets := [⟨0, 5, [⟨[], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨5, 0, [⟨[1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨2, 2, [⟨[1, 1], [2, 1], 1, 0⟩, ⟨[2, 1], [1, 1], 0, 1⟩]⟩, ⟨3, 1, [⟨[1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨0, 1, 0, 119262618309847154688⟩], [⟨0, 2, 244989801406982258688, 0⟩, ⟨2, 0, 113765549963969314816, 0⟩, ⟨0, 0, 0, 1505578256031925075968⟩], [⟨0, 3, 160873487209188548608, 0⟩, ⟨2, 1, 0, 38259264368811397120⟩, ⟨0, 1, 0, 278929294615140065280⟩], [⟨0, 4, 0, 213538008555924545536⟩, ⟨2, 2, 0, 96145025416706793472⟩, ⟨4, 0, 0, 33371582514254483520⟩, ⟨0, 2, 1970984637871142567936, 0⟩, ⟨2, 0, 549782764286498236160, 0⟩, ⟨0, 0, 0, 768503100316373635072⟩], [⟨0, 5, 31293200548568263168, 0⟩, ⟨2, 3, 0, 75330948175843127936⟩, ⟨4, 1, 0, 36187632367739995840⟩, ⟨0, 3, 0, 275637057719747668992⟩, ⟨2, 1, 879130042605318267520, 0⟩, ⟨0, 1, 0, 135821997099171069440⟩], [⟨6, 0, 0, 4659093363796784025⟩, ⟨0, 4, 25443842016788139520, 0⟩, ⟨2, 2, 0, 15571318444177756800⟩, ⟨4, 0, 63951737061882740700, 0⟩, ⟨0, 2, 0, 261477129459628086272⟩, ⟨2, 0, 0, 43818434971964140800⟩, ⟨0, 0, 276151043490289676800, 0⟩], [⟨0, 0, 2099546076924231696384, 0⟩], [⟨0, 1, 0, 165805180300505628672⟩]] }

def sideF : SideG := gridSideF cert 5
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem slack : slackOKG cert sideF sideG' 1 1 11 10 11 (-10) = true := by decide +kernel
theorem pos : posOKGopen 1 1 11 10 11 (-10) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 11 (-10) =
    [0, -3919199439025751739961172274708480, 0, 0, 0, 0] := by
  decide +kernel
theorem noroot : norootOKG cert sideF sideG' 1 1 11 10 11 (-10) = true := by
  decide +kernel

#print axioms sideOK_F
#print axioms sideOK_G
#print axioms certWF
#print axioms desc
#print axioms slack
#print axioms pos
#print axioms classPolyG_eq
#print axioms noroot

end JSP773.Cert.TriDI121
