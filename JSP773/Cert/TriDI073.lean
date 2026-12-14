import JSP773.TriD0

/-!
# §5 identity 73 of `src/data/small-identities.json`: `(k, ℓ) = (10, 3)`

`w = 6`, `o = 2`, `(x, y, s, t) = (2, 2, 0, 2)`, slope range `ρ = 33/10`, main class
`(I, J) = (20, -6)`; 36 certificate rows in 7 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG103.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI073

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 6, o := 2, s := 0, t0 := 2, A := 2, B := 2,
    shF := [1, 7], shG := [49, 343],
    jets := [⟨1, 5, [⟨[1], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 4, [⟨[1, 1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨3, 3, [⟨[1, 1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨4, 2, [⟨[1, 1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨5, 1, [⟨[1, 1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨6, 0, [⟨[1, 1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨1, 0, 0, 64551262494839644617926129106699681792000⟩], [⟨2, 0, 19964875748111134082490390081505748582400, 0⟩, ⟨0, 0, 0, 632231621960785854498940229989340125593600⟩], [⟨5, 0, 436318890809582522173726326667369512960, 0⟩, ⟨3, 0, 0, 47671128383608922941902600167798027059200⟩, ⟨1, 0, 1256080407426401372813751895593070496317440, 0⟩], [⟨2, 2, 0, 12952296303478783379589932808679312588800⟩, ⟨8, 0, 0, 648796074305591285259689669166000000⟩, ⟨0, 2, 1042738096065212055390647689387365905203200, 0⟩, ⟨6, 0, 81824710073082463520864500330974297600, 0⟩, ⟨4, 0, 0, 3073647584484894953040691698923731488000⟩, ⟨2, 0, 48076544898015878168223784289064046886400, 0⟩, ⟨0, 0, 0, 1413919621082755256485720441333814750332800⟩], [⟨5, 2, 33719114918255558302307577734553600, 0⟩, ⟨11, 0, 0, 3259638584760482285610406047770880⟩, ⟨3, 2, 0, 37725759974786749692505749980485632000⟩, ⟨9, 0, 534879207378103422568979921800924800, 0⟩, ⟨1, 2, 256399272833179424031634804242051686400, 0⟩, ⟨7, 0, 0, 30463721747655317700961225189429923840⟩, ⟨5, 0, 704902334867196154010842624843143525120, 0⟩, ⟨3, 0, 0, 5901667515447916721330079200494261543680⟩, ⟨1, 0, 10967329476719715717209917974157792778880, 0⟩], [⟨0, 4, 7286080830839668620546420308616806400, 0⟩, ⟨6, 2, 0, 31825441488693825353633776351027200⟩, ⟨12, 0, 0, 11807454161556583749486338160375⟩, ⟨4, 2, 102751099222432094271996676277760000, 0⟩, ⟨10, 0, 1289684397066911014987869876655402, 0⟩, ⟨2, 2, 0, 6288838495986871572622862092664832000⟩, ⟨8, 0, 0, 47011381625185516542554972412267705⟩, ⟨0, 2, 0, 115199273020677373562152212544710758400⟩, ⟨6, 0, 773914502144759774961008529621551756, 0⟩, ⟨4, 0, 0, 3931787771673817250124388772337626745⟩, ⟨2, 0, 20022597116119787550469969623148646442, 0⟩, ⟨0, 0, 232146042322988678039232429498135921225, 0⟩], [⟨2, 0, 70078719739119682681058717783755181260800, 0⟩, ⟨0, 0, 0, 4708209781852045610696476614904119990681600⟩]] }

def sideF : SideG := gridSideF cert 10
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem ptSlack : ptSlackOKG cert sideF sideG' 20 (-6) 33 10 = true := by
  decide +kernel
theorem pos : posOKG 33 10 33 10 20 (-6) = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' 20 (-6) =
    [0, -42999521141016553132776600364300522254367935935978077101794898050914713600000000, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The classes other than `(I, J)` that tie for the leading degree at the
closed endpoint `ρ = 33/10`; each of their class polynomials vanishes there. -/
def others : List (Int × Int) := []

theorem ends : endsOKG cert sideF sideG' 20 (-6) 33 10 others = true := by
  decide +kernel

theorem main_ne : ph (classPolyG cert sideF sideG' 20 (-6)) 10 33 ≠ 0 := by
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

end JSP773.Cert.TriDI073
