import JSP773.TriH0
import JSP773.Cert.TriDI015

/-!
# The general marked-point replay of §5 identity 15 (`(k, ℓ) = (5, 3)`, `w = 9`)

The `decide +kernel` replays of `JSP773/TriH0.lean`'s checks for this identity.  The certificate,
the two sides and the slope data are taken from `JSP773/Cert/TriDI015.lean` unchanged; nothing
there is edited and no literal is transcribed twice.

`marksG_015` is the whole general two-sided marked-point check: every level pair of the two sides,
every level power `(X, Y)` with `X, Y ≥ 1` and `X + Y < w`, every `(p, q)` with `pX + qY < w`, and
every label class `(D₁, D₂)` of weight below the remaining budget.  Recomputed in Python first
(`src/data/verify_small.py`'s route extended to `D₁ ≠ []`): 0 failures over all 48 identities of
the five length pairs.
-/

set_option maxRecDepth 4000000

namespace JSP773.Cert.TriH015

open JSP773.TriC0 JSP773.TriC1 JSP773.TriD JSP773.TriH

def cert : Cert := TriDI015.cert
def sideF : SideG := TriDI015.sideF
def sideG' : SideG := TriDI015.sideG'

/-- The expansion table, hoisted out of the blocks: one table serves every block, because
`JSP773.TriH.certAt` changes neither `jets` nor `shF`/`shG`. -/
def Ltab : List (List Ent) := expandAll true cert.shF cert.shG (capMax cert) cert.jets

theorem certWFX_015 : certWFX cert = true := by decide +kernel
theorem sideMarkOK_F : sideMarkOK sideF = true := by decide +kernel
theorem sideMarkOK_G : sideMarkOK sideG' = true := by decide +kernel
theorem bndOK_015 : bndOK cert sideF sideG' 64 = true := by decide +kernel

/-- **The general marked-point certificate of identity 15.** -/
theorem marksG_015 : marksOKG cert sideF sideG' Ltab = true := by decide +kernel

#print axioms certWFX_015
#print axioms sideMarkOK_F
#print axioms sideMarkOK_G
#print axioms bndOK_015
#print axioms marksG_015

end JSP773.Cert.TriH015
