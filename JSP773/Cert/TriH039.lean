import JSP773.TriH0
import JSP773.Cert.TriDI039

/-!
# The general marked-point replay of §5 identity 39 (`(k, ℓ) = (7, 3)`, `w = 9`)

The `decide +kernel` replays of `JSP773/TriH0.lean`'s checks for this identity.  The certificate,
the two sides and the slope data are taken from `JSP773/Cert/TriDI039.lean` unchanged; nothing
there is edited and no literal is transcribed twice.

`marksG_039` is the whole general two-sided marked-point check: every level pair of the two sides,
every level power `(X, Y)` with `X, Y ≥ 1` and `X + Y < w`, every `(p, q)` with `pX + qY < w`, and
every label class `(D₁, D₂)` of weight below the remaining budget.  Recomputed in Python first
(`src/data/verify_small.py`'s route extended to `D₁ ≠ []`): 0 failures over all 48 identities of
the five length pairs.
-/

set_option maxRecDepth 4000000

namespace JSP773.Cert.TriH039

open JSP773.TriC0 JSP773.TriC1 JSP773.TriD JSP773.TriH

def cert : Cert := TriDI039.cert
def sideF : SideG := TriDI039.sideF
def sideG' : SideG := TriDI039.sideG'

/-- The expansion table, hoisted out of the blocks: one table serves every block, because
`JSP773.TriH.certAt` changes neither `jets` nor `shF`/`shG`. -/
def Ltab : List (List Ent) := expandAll true cert.shF cert.shG (capMax cert) cert.jets

theorem certWFX_039 : certWFX cert = true := by decide +kernel
theorem sideMarkOK_F : sideMarkOK sideF = true := by decide +kernel
theorem sideMarkOK_G : sideMarkOK sideG' = true := by decide +kernel
theorem bndOK_039 : bndOK cert sideF sideG' 64 = true := by decide +kernel

/-- **The general marked-point certificate of identity 39.** -/
theorem marksG_039 : marksOKG cert sideF sideG' Ltab = true := by decide +kernel

#print axioms certWFX_039
#print axioms sideMarkOK_F
#print axioms sideMarkOK_G
#print axioms bndOK_039
#print axioms marksG_039

end JSP773.Cert.TriH039
