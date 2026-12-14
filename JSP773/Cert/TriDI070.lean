import JSP773.TriD0

/-!
# §5 identity 70 of `src/data/small-identities.json`: `(k, ℓ) = (10, 3)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 1, 2)`, slope range `ρ = 3`, main class
`(I, J) = (13, -4)`; 37 certificate rows in 7 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG103.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI070

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 1, t0 := 2, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [2, 1], 1, 0⟩, ⟨[2, 1, 1], [1, 1], 0, 1⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨1, 0, 821698930375890635925881331835207680, 0⟩], [⟨0, 2, 0, 4268944958997088456255952885443461120⟩, ⟨4, 0, 14247923890054695044750143782912000, 0⟩, ⟨2, 0, 0, 1430505649866915506129587107397632000⟩, ⟨0, 0, 26720685045132131337225301970135285760, 0⟩], [⟨3, 2, 0, 13771275810366283730667719000064000⟩, ⟨9, 0, 287118229300802152116360456960, 0⟩, ⟨1, 2, 632906106166647720884027292266004480, 0⟩, ⟨7, 0, 0, 47286072226245020545704298245120⟩, ⟨5, 0, 1302106406971132497619130454286848, 0⟩, ⟨3, 0, 27807850907879562603981496640885760, 0⟩, ⟨1, 0, 0, 1097112099613779489293578581899851008⟩], [⟨12, 0, 0, 59018581208413469910221955⟩, ⟨4, 2, 0, 11782344507607057686540656140800⟩, ⟨10, 0, 0, 30687345182917338218909523918⟩, ⟨2, 2, 1004358325189576826289077279769600, 0⟩, ⟨8, 0, 3983771039855022611272369447155, 0⟩, ⟨0, 2, 0, 1936689255146647578587432645583360⟩, ⟨6, 0, 0, 161443440380894953074896399100804⟩, ⟨4, 0, 2531369908757213778626979510640275, 0⟩, ⟨2, 0, 0, 11702240545280201120526517626700878⟩, ⟨0, 0, 0, 4759451802065642245943343186537315⟩], [⟨1, 4, 26459377475917681441743779266560, 0⟩, ⟨7, 2, 26348708258000041565546294400, 0⟩, ⟨13, 0, 0, 2558004285815947900788285⟩, ⟨5, 2, 0, 838984812503461129020515704704⟩, ⟨11, 0, 653508565364674346349475310, 0⟩, ⟨3, 2, 304161776766638685792950532480, 0⟩, ⟨9, 0, 0, 41862028754151841256807197555⟩, ⟨1, 2, 0, 259791741907579105659150899250816⟩, ⟨7, 0, 1076952586447859056920639520580, 0⟩, ⟨5, 0, 0, 12374422699042070913453301567187⟩, ⟨3, 0, 71279711350226923471929876624750, 0⟩, ⟨1, 0, 331521994625120833799520662744547, 0⟩], [⟨0, 0, 51933228032283922149885043050975068160, 0⟩], [⟨3, 0, 127748990485364802354442093894041600, 0⟩, ⟨1, 0, 0, 4587745235392559848781489725015326720⟩]] }

def sideF : SideG := gridSideF cert 10
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 13 (-4) 3 1 = true := by
  decide +kernel
theorem pos : posOKG 3 1 3 1 13 (-4) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 13 (-4) =
    [0, 7966669124145687148675175975041193713235545011488947261382401720320000000, -2509814580107863155476643725198006118807158528906799193599686737920000000, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 3`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := [(7, (-2))]

theorem ends : endsOKG cert sideF sideG' 13 (-4) 3 1 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 13 (-4)) 1 3 ≠ 0 := by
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

end JSP773.Cert.TriDI070
