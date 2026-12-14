import JSP773.TriH0
import JSP773.Cert.TriDI026

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriHTest

open JSP773.TriC0 JSP773.TriC1 JSP773.TriD JSP773.TriH

def cert : Cert := TriDI026.cert
def sideF : SideG := TriDI026.sideF
def sideG' : SideG := TriDI026.sideG'

def Ltab : List (List Ent) := expandAll true cert.shF cert.shG (capMax cert) cert.jets

theorem wfx : certWFX cert = true := by decide +kernel
theorem smF : sideMarkOK sideF = true := by decide +kernel
theorem smG : sideMarkOK sideG' = true := by decide +kernel
theorem bnd : bndOK cert sideF sideG' 12 = true := by decide +kernel
theorem nblocks : (blocksG cert sideF sideG').length = 126 := by decide +kernel
theorem marks : marksOKG cert sideF sideG' Ltab = true := by decide +kernel

#print axioms marks

end JSP773.Cert.TriHTest
