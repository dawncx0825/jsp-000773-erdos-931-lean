import JSP773.TriD0

/-!
# One real §5 identity, as a `JSP773.TriD` instance (acceptance test)

The `(k, ℓ) = (7, 3)` identity of `src/data/small-identities.json` with `w = 5`, `o = 2`,
`(x, y, s, t) = (1, 2, 1, 2)` and slope range `[2, 17/8)`, main class
`(I, J) = (17, -8)`.  It is here only to check that the definitions of `JSP773/TriD0.lean` agree
with the conventions of the data the cloud will feed them: `sideOK`, `certWFG`, the slack check,
the Bernstein check and the value of `classPolyG` are all replayed by `decide +kernel`, and the
class polynomial is compared against the value `src/data/verify_small.py` computes.
-/

set_option maxRecDepth 100000

namespace JSP773.Cert.TriDSmall

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate: `s`/`A` are the centre/outer exponents of the `f` side, `t0`/`B` those of
the `g` side (`verify_small.py`'s `s, x, t, y`). -/
def cert : Cert :=
  { w := 5, o := 2, s := 1, t0 := 2, A := 1, B := 2,
    shF := [1, 6], shG := [36, 216],
    jets := [⟨0, 5, [⟨[], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨5, 0, [⟨[1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨2, 2, [⟨[1, 1], [2, 1], 1, 0⟩, ⟨[2, 1], [1, 1], 0, 1⟩]⟩, ⟨3, 1, [⟨[1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨0, 0, 32755370022810546477465600000, 0⟩], [⟨2, 0, 4697797028321831052810240000, 0⟩, ⟨0, 0, 0, 71089981112702422040739840000⟩], [⟨0, 2, 0, 39345029990767181693675520000⟩, ⟨4, 0, 585604706835537236203776000, 0⟩, ⟨2, 0, 0, 24565465431873440052636672000⟩, ⟨0, 0, 158522677165568815763521536000, 0⟩], [⟨2, 2, 1370741368875725989868544000, 0⟩, ⟨6, 0, 16871849544412484513841600, 0⟩, ⟨0, 2, 0, 30588548610465261862101504000⟩, ⟨4, 0, 0, 1056102561027002982138508800⟩, ⟨2, 0, 12995106946708237593566284800, 0⟩, ⟨0, 0, 18424612067080892115791462400, 0⟩], [⟨0, 4, 360570841414058890736640000, 0⟩, ⟨4, 2, 15791367820342576289385600, 0⟩, ⟨8, 0, 0, 1216281706381531377571200⟩, ⟨2, 2, 0, 113100750523594075844851200⟩, ⟨6, 0, 72537297939928634652991200, 0⟩, ⟨0, 2, 0, 2043754472765340199350374400⟩, ⟨4, 0, 0, 1288884846388825572564652800⟩, ⟨2, 0, 7550172678929811334868620800, 0⟩, ⟨0, 0, 0, 5410891298815190595283968000⟩], [⟨10, 0, 0, 5830952263571405957203⟩, ⟨0, 4, 49368416350944356974080000, 0⟩, ⟨4, 2, 3069740895881113991745600, 0⟩, ⟨8, 0, 301329298836339641613060, 0⟩, ⟨2, 2, 0, 20552407497833685645427200⟩, ⟨6, 0, 0, 2796066917135154277783280⟩, ⟨0, 2, 0, 281353475102881052521958400⟩, ⟨4, 0, 0, 21695184298325977163851840⟩, ⟨2, 0, 148868781555213628560529920, 0⟩, ⟨0, 0, 205101776456183459346259968, 0⟩], [⟨0, 0, 18721187335190238063943680000, 0⟩], [⟨2, 0, 0, 5979074224516291871788032000⟩, ⟨0, 0, 53362465069053933910720512000, 0⟩]] }

def sideF : SideG := gridSideF cert 7
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel

/-- The falling-factorial check of `JSP773.TriC6.certDescOK`, which `JSP773.TriD.leadInf_JvalG`
rests on.  Verified in Python first for all 1262 `B_k` that the 48 identities of the five pairs
use (0 failures). -/
theorem desc : certDescOK cert = true := by decide +kernel
theorem slack : slackOKG cert sideF sideG' 2 1 17 8 (17) (-8) = true := by decide +kernel
theorem noroot : norootOKG cert sideF sideG' 2 1 17 8 (17) (-8) = true := by
  decide +kernel
theorem pos : posOKGopen 2 1 17 8 (17) (-8) = true := by decide +kernel

/-- **The acceptance test**: `classPolyG` reproduces `verify_small.py`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' (17) (-8) = [0, 1560672284889207452514452926940131098624000000000, 0, 0, 0, 0] := by decide +kernel

#print axioms sideOK_F
#print axioms sideOK_G
#print axioms certWF
#print axioms desc
#print axioms slack
#print axioms noroot
#print axioms pos
#print axioms classPolyG_eq

end JSP773.Cert.TriDSmall
