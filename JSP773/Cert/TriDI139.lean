import JSP773.TriD0

/-!
# §5 identity 139 of `src/data/small-identities.json`: `(k, ℓ) = (7, 4)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 2, 0)`, slope range `ρ = 8/5`, main class
`(I, J) = (10, -6)`; 31 certificate rows in 8 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG74.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI139

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 2, t0 := 0, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨0, 6, [⟨[], [1, 1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [2, 1], 1, 0⟩, ⟨[2, 1, 1], [1, 1], 0, 1⟩]⟩],
    rows := [[⟨0, 0, 1059586892588190189588774912000000, 0⟩], [⟨0, 1, 0, 4831775811195889141208914329600000⟩], [⟨0, 2, 6493068401029970488213379235840000, 0⟩, ⟨2, 0, 219374560852015783667668225920000, 0⟩, ⟨0, 0, 0, 6410731822885588743850225582080000⟩], [⟨0, 3, 564512937601727855331348534067200, 0⟩, ⟨2, 1, 0, 206105827706726371551112366080000⟩, ⟨0, 1, 12722722197792141352919814119424000, 0⟩], [⟨0, 4, 582380549126728158016194560000, 0⟩, ⟨6, 0, 1573112531130340204698123150560, 0⟩, ⟨2, 2, 0, 75382837907735847938343283916800⟩, ⟨4, 0, 0, 116730906248404852797247511372800⟩, ⟨0, 2, 335392518966903119150870898073600, 0⟩, ⟨2, 0, 1056092152495482318994031069760000, 0⟩, ⟨0, 0, 0, 819784202581778974323782027304960⟩], [⟨2, 3, 15412582411375336725521467653120, 0⟩, ⟨4, 1, 0, 3634301466271793565426709579776⟩, ⟨0, 3, 0, 17091433349592593000201921925120⟩, ⟨2, 1, 0, 117528226297905842310372410108928⟩, ⟨0, 1, 0, 157889797192009566186199408029696⟩], [⟨2, 4, 169025915040195458448808785600, 0⟩, ⟨8, 0, 1547203037056295265504999561, 0⟩, ⟨4, 2, 0, 550630235703222093998261323648⟩, ⟨0, 4, 379792820880462168561111609600, 0⟩, ⟨6, 0, 0, 84815494320026469648079827228⟩, ⟨2, 2, 0, 68968774189108543205447048064⟩, ⟨4, 0, 11026646776036775562920567930800, 0⟩, ⟨0, 2, 0, 3162563646755778848959096140288⟩, ⟨2, 0, 0, 57592129909803658311418413432960⟩, ⟨0, 0, 31845048920271988294497911914752, 0⟩], [⟨0, 0, 0, 113763357521631267784306880702054400⟩]] }

def sideF : SideG := gridSideF cert 7
def sideG' : SideG := gridSideG cert 4

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 10 (-6) 8 5 = true := by
  decide +kernel
theorem pos : posOKG 8 5 8 5 10 (-6) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 10 (-6) =
    [0, 0, 4355837950793631229260416536174811624125759488000000000, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 8/5`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 10 (-6) 8 5 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 10 (-6)) 5 8 ≠ 0 := by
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

end JSP773.Cert.TriDI139
