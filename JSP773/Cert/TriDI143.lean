import JSP773.TriD0

/-!
# §5 identity 143 of `src/data/small-identities.json`: `(k, ℓ) = (9, 4)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 3, 0)`, slope range `ρ = 2`, main class
`(I, J) = (21, -10)`; 38 certificate rows in 7 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG94.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI143

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 3, t0 := 0, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [2, 1], 1, 0⟩, ⟨[2, 1, 1], [1, 1], 0, 1⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨2, 0, 1902385869945215551715580346368000, 0⟩, ⟨0, 0, 0, 168190940762985930927557887918080000⟩], [⟨0, 3, 0, 67606248688036962332136289763328000⟩, ⟨2, 1, 5020752839797362250410492887040000, 0⟩, ⟨0, 1, 0, 44747641225789448866119723220992000⟩], [⟨0, 4, 84912624837779992494316982108160, 0⟩, ⟨8, 0, 0, 730062891953120511798797568000⟩, ⟨2, 2, 0, 3178335606044772875471518766080000⟩, ⟨6, 0, 106725573595042284609863051059200, 0⟩, ⟨0, 2, 90482842989260145327416847237120000, 0⟩, ⟨4, 0, 0, 5560308474168997160913715923425280⟩, ⟨2, 0, 117032312978345347442772450078105600, 0⟩, ⟨0, 0, 0, 712906545395405119900166886343311360⟩], [⟨0, 5, 0, 1270165994307770866436125900800000⟩, ⟨4, 3, 138693871774676130623054668800, 0⟩, ⟨8, 1, 0, 15958455123279475156617568000⟩, ⟨2, 3, 278634568217955616181258991744000, 0⟩, ⟨6, 1, 2311285030252385331184888960000, 0⟩, ⟨0, 3, 14416312644369219674140778107699200, 0⟩, ⟨4, 1, 0, 67700961296860881391997655280640⟩, ⟨2, 1, 0, 762053881363019754226699412300800⟩, ⟨0, 1, 0, 35240926560882175165481731246325760⟩], [⟨8, 2, 0, 21334889843532957385532115816⟩, ⟨12, 0, 1289935563380544369634065, 0⟩, ⟨2, 4, 0, 5102964814842735490284898032000⟩, ⟨6, 2, 1451790824133830793443312433360, 0⟩, ⟨10, 0, 5007875323402045825825038975, 0⟩, ⟨0, 4, 57279291365203599938431933440000, 0⟩, ⟨4, 2, 0, 29607603437662004438803176873888⟩, ⟨8, 0, 0, 239427241490150235852499559520⟩, ⟨2, 2, 245565223478667444710990146840320, 0⟩, ⟨6, 0, 0, 1319453867582392494593168610300⟩, ⟨0, 2, 0, 883574393841831720583545155076096⟩, ⟨4, 0, 145275348773822849333612403822720, 0⟩, ⟨2, 0, 0, 1373446099200665379995882626723200⟩, ⟨0, 0, 2925697079808119519258679557775360, 0⟩], [⟨0, 0, 522725445828602644630580387905536000, 0⟩], [⟨0, 1, 86436754545253879744024218886471680, 0⟩]] }

def sideF : SideG := gridSideF cert 9
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 21 (-10) 2 1 = true := by
  decide +kernel
theorem pos : posOKG 2 1 2 1 21 (-10) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 21 (-10) =
    [-18577438564737277085454956762455123882648849345509003806055994490880000000, 5143238443186145260368139081212349573172237222778190182324633600000000000, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 2`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := [(5, (-2)), (13, (-6)), (17, (-8))]

theorem ends : endsOKG cert sideF sideG' 21 (-10) 2 1 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 21 (-10)) 1 2 ≠ 0 := by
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

end JSP773.Cert.TriDI143
