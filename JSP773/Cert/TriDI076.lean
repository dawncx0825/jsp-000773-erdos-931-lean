import JSP773.TriD0

/-!
# §5 identity 76 of `src/data/small-identities.json`: `(k, ℓ) = (10, 3)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 1, 2)`, slope range `ρ ∈ (10/3, 7/2)`, main class
`(I, J) = (7, -2)`; 36 certificate rows in 8 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG103.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI076

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 1, t0 := 2, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [2, 1], 1, 0⟩, ⟨[2, 1, 1], [1, 1], 0, 1⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨2, 0, 0, 105360393365072642445021390301752018862080000⟩, ⟨0, 0, 9768658474138164989151204685050585257764454400, 0⟩], [⟨3, 0, 0, 601154151473078689198021793963565907968000⟩, ⟨1, 0, 0, 420875706883809258269620051909565902277836800⟩], [⟨0, 2, 65414415284090087706924667962403355193507840, 0⟩, ⟨6, 0, 70553457405863392596401892322313679421440, 0⟩, ⟨4, 0, 0, 8934905799674154634952160254234272064716800⟩, ⟨2, 0, 277006306728364725757298749423266509473628160, 0⟩, ⟨0, 0, 0, 2375512607394065065314024060387193255867269120⟩], [⟨9, 0, 0, 18916912169426331384261424883816555520⟩, ⟨1, 2, 6750809575458623797147376042472503456563200, 0⟩, ⟨7, 0, 6782642876597224058960759481246866288640, 0⟩, ⟨5, 0, 0, 325074619809716395694776210063838110611456⟩, ⟨3, 0, 2775312835421991269232575117816589249146880, 0⟩, ⟨1, 0, 2392866929766086172799801236412204655655936, 0⟩], [⟨4, 2, 0, 359834639381039551383298154190222950400⟩, ⟨10, 0, 2725043169920644228581776085226282368, 0⟩, ⟨2, 2, 0, 46995566911466662224513028191156933427200⟩, ⟨8, 0, 0, 225540878400157882335485396942883669120⟩, ⟨0, 2, 240878060576349607481501089265563396177920, 0⟩, ⟨6, 0, 6368389138171909323722722566330332400384, 0⟩, ⟨4, 0, 0, 62622705836706573166215469367223702170880⟩, ⟨2, 0, 220540521446561691451448095948859521611648, 0⟩, ⟨0, 0, 196295539448536561607524059922747564855680, 0⟩], [⟨13, 0, 0, 766744536153769096945453012403955⟩, ⟨5, 2, 0, 22432794658687235117761912666005553152⟩, ⟨11, 0, 40754109992715534019585864005048498, 0⟩, ⟨3, 2, 61990286560181569526739900191921111040, 0⟩, ⟨9, 0, 61411633611871945944083669583538115, 0⟩, ⟨1, 2, 1103816625497020616904443340630501507072, 0⟩, ⟨7, 0, 0, 38707097236904773734208367560142097156⟩, ⟨5, 0, 921088307890733122615487819315257205699, 0⟩, ⟨3, 0, 0, 6454964408000452292121544685757377075022⟩, ⟨1, 0, 7075478206857019944593748990838472492301, 0⟩], [⟨0, 0, 0, 7214742113199062175526875705558358214332907520⟩], [⟨1, 0, 0, 21840628781598582993382518673232205604454400⟩]] }

def sideF : SideG := gridSideF cert 10
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem slack : slackOKG cert sideF sideG' 10 3 7 2 7 (-2) = true := by decide +kernel
theorem pos : posOKGopen 10 3 7 2 7 (-2) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 7 (-2) =
    [0, 0, 18151280198564877374376119921879023226844706686979911411575339105019494400000, -4419101363517142836553873767400084538435378578955487616505107733859532800000, 0, 0, 0] := by
  decide +kernel
theorem noroot : norootOKG cert sideF sideG' 10 3 7 2 7 (-2) = true := by
  decide +kernel

#print axioms sideOK_F
#print axioms sideOK_G
#print axioms certWF
#print axioms desc
#print axioms slack
#print axioms pos
#print axioms classPolyG_eq
#print axioms noroot

end JSP773.Cert.TriDI076
