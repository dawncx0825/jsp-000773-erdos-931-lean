import JSP773.TriD0

/-!
# §5 identity 69 of `src/data/small-identities.json`: `(k, ℓ) = (9, 3)`

`w = 6`, `o = 2`, `(x, y, s, t) = (3, 1, 4, 1)`, slope range `ρ ∈ (4, 9/2)`, main class
`(I, J) = (-4, 1)`; 35 certificate rows in 9 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG93.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI069

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 4, t0 := 1, A := 3, B := 1,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨0, 6, [⟨[], [1, 1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [2, 1, 1, 1], 1, 0⟩, ⟨[2], [1, 1, 1, 1], 0, 1⟩]⟩, ⟨2, 3, [⟨[1, 1], [2, 1, 1], 1, 0⟩, ⟨[2, 1], [1, 1, 1], 0, 1⟩]⟩],
    rows := [[⟨8, 0, 291393015566050148679171578173212872960, 0⟩, ⟨6, 0, 0, 52855138490311794218200001385563222631424⟩, ⟨4, 0, 3337891084997186534788754622905258173460480, 0⟩, ⟨2, 0, 0, 84090907655329560073492868990620254379032576⟩, ⟨0, 0, 676766761232331249050974124599121317252300800, 0⟩], [⟨8, 0, 0, 26656443353041961333376865194555664640⟩, ⟨6, 0, 4284125745240642109328129003967731787776, 0⟩, ⟨4, 0, 0, 244542195797955566273364873634634897920000⟩, ⟨2, 0, 5846699747438647012959891826138760971485184, 0⟩, ⟨0, 0, 0, 48210566674378594965139920020994803804405760⟩], [⟨8, 0, 18853729915949199912940789027720471968, 0⟩, ⟨6, 0, 0, 2229665155658141398596294954479528811200⟩, ⟨4, 0, 78050009802252941096887222692808991666176, 0⟩, ⟨2, 0, 0, 833504748658682869787715666726840777989120⟩, ⟨0, 0, 1378949476521365478238543139117125918457856, 0⟩], [⟨8, 0, 0, 289335897833876689708086025114530344⟩, ⟨6, 0, 26778788680829528702491642287649511360, 0⟩, ⟨4, 0, 0, 772012511402523868711844016053582048512⟩, ⟨2, 0, 4068424493634214335554309663349532080640, 0⟩, ⟨0, 0, 53901818521214128271715813278530937389056, 0⟩], [⟨8, 0, 162339618630961867184273579405596775, 0⟩, ⟨6, 0, 0, 7957017659119900590505361962727695736⟩, ⟨4, 0, 56860182991423515076797092011690411120, 0⟩, ⟨2, 0, 547181833643440717789107983957288884736, 0⟩, ⟨0, 0, 0, 1867473003799456459346686210608883138560⟩], [⟨6, 0, 13946705829475698357118999326694034, 0⟩, ⟨4, 0, 72601592570051649944740338171477080, 0⟩, ⟨2, 0, 0, 5637066292155001801199992400584274944⟩, ⟨0, 0, 0, 9034626988534752787789019955500974080⟩], [⟨6, 0, 2974941788574013489361793169499630, 0⟩, ⟨4, 0, 0, 41581047266225852879638585705305352⟩, ⟨2, 0, 0, 63565793619142565460201638532981760⟩, ⟨0, 0, 318534973685270101380312426765975552, 0⟩], [⟨0, 0, 737540428347219002882046121374932297318400, 0⟩], [⟨0, 0, 117224272858660891928459126984343512678400, 0⟩]] }

def sideF : SideG := gridSideF cert 9
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem slack : slackOKG cert sideF sideG' 4 1 9 2 (-4) 1 = true := by decide +kernel
theorem pos : posOKGopen 4 1 9 2 (-4) 1 = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' (-4) 1 =
    [0, 0, 84913931049122519809271690477296313297761954558485987663544320000000, 0, 0, 0, 0] := by
  decide +kernel
theorem noroot : norootOKG cert sideF sideG' 4 1 9 2 (-4) 1 = true := by
  decide +kernel

#print axioms sideOK_F
#print axioms sideOK_G
#print axioms certWF
#print axioms desc
#print axioms slack
#print axioms pos
#print axioms classPolyG_eq
#print axioms noroot

end JSP773.Cert.TriDI069
