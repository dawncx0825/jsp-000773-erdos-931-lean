import JSP773.TriH0
import JSP773.Cert.TriDI080

set_option maxRecDepth 4000000

namespace JSP773.Cert.TriH080

open JSP773.TriC0 JSP773.TriC1 JSP773.TriD JSP773.TriH

def cert : Cert := TriDI080.cert
def sideF : SideG := TriDI080.sideF
def sideG' : SideG := TriDI080.sideG'

/-- The expansion table, hoisted out of the blocks: one table serves every block, because
`JSP773.TriH.certAt` changes neither `jets` nor `shF`/`shG`. -/
def Ltab : List (List Ent) := expandAll true cert.shF cert.shG (capMax cert) cert.jets

theorem certWFX_080 : certWFX cert = true := by decide +kernel
theorem sideMarkOK_F : sideMarkOK sideF = true := by decide +kernel
theorem sideMarkOK_G : sideMarkOK sideG' = true := by decide +kernel
theorem bndOK_080 : bndOK cert sideF sideG' 64 = true := by decide +kernel

/-- **The general marked-point certificate of identity 80.** -/
theorem marksG_080 : marksOKG cert sideF sideG' Ltab = true := by decide +kernel

#print axioms certWFX_080
#print axioms sideMarkOK_F
#print axioms sideMarkOK_G
#print axioms bndOK_080
#print axioms marksG_080

end JSP773.Cert.TriH080
