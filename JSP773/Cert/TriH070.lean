import JSP773.TriH0
import JSP773.Cert.TriDI070

set_option maxRecDepth 4000000

namespace JSP773.Cert.TriH070

open JSP773.TriC0 JSP773.TriC1 JSP773.TriD JSP773.TriH

def cert : Cert := TriDI070.cert
def sideF : SideG := TriDI070.sideF
def sideG' : SideG := TriDI070.sideG'

/-- The expansion table, hoisted out of the blocks: one table serves every block, because
`JSP773.TriH.certAt` changes neither `jets` nor `shF`/`shG`. -/
def Ltab : List (List Ent) := expandAll true cert.shF cert.shG (capMax cert) cert.jets

theorem certWFX_070 : certWFX cert = true := by decide +kernel
theorem sideMarkOK_F : sideMarkOK sideF = true := by decide +kernel
theorem sideMarkOK_G : sideMarkOK sideG' = true := by decide +kernel
theorem bndOK_070 : bndOK cert sideF sideG' 64 = true := by decide +kernel

/-- **The general marked-point certificate of identity 70.** -/
theorem marksG_070 : marksOKG cert sideF sideG' Ltab = true := by decide +kernel

#print axioms certWFX_070
#print axioms sideMarkOK_F
#print axioms sideMarkOK_G
#print axioms bndOK_070
#print axioms marksG_070

end JSP773.Cert.TriH070
