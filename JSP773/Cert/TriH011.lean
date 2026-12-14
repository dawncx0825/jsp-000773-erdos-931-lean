import JSP773.TriExpanded
import JSP773.Cert.TriTab011R6
import JSP773.Cert.TriTab011R7

namespace JSP773.Cert.TriH011
open JSP773.TriC0 JSP773.TriD JSP773.TriH JSP773.Cert.TriDI011
set_option maxRecDepth 4000000
set_option Elab.async false

private theorem lenF : sideF.levs.length = 4 := by decide +kernel
private theorem lenG : sideG'.levs.length = 3 := by decide +kernel
theorem certWFX_011 : certWFX cert = true := by decide +kernel
theorem sideMarkOK_F : sideMarkOK sideF = true := by decide +kernel
theorem sideMarkOK_G : sideMarkOK sideG' = true := by decide +kernel
theorem bndOK_011 : bndOK cert sideF sideG' 64 = true := by decide +kernel

private theorem pair_0_0 : boundedIdx cert sideF sideG' 0 0 = true :=
  bounded_of_table cert sideF sideG' 0 0 7 tab7 (by decide +kernel) table7 (by decide +kernel)

private theorem pair_0_1 : boundedIdx cert sideF sideG' 0 1 = true :=
  bounded_of_table cert sideF sideG' 0 1 6 tab6 (by decide +kernel) table6 (by decide +kernel)

private theorem pair_0_2 : boundedIdx cert sideF sideG' 0 2 = true :=
  bounded_of_table cert sideF sideG' 0 2 7 tab7 (by decide +kernel) table7 (by decide +kernel)

private theorem pair_1_0 : boundedIdx cert sideF sideG' 1 0 = true :=
  bounded_of_table cert sideF sideG' 1 0 7 tab7 (by decide +kernel) table7 (by decide +kernel)

private theorem pair_1_1 : boundedIdx cert sideF sideG' 1 1 = true :=
  bounded_of_table cert sideF sideG' 1 1 6 tab6 (by decide +kernel) table6 (by decide +kernel)

private theorem pair_1_2 : boundedIdx cert sideF sideG' 1 2 = true :=
  bounded_of_table cert sideF sideG' 1 2 7 tab7 (by decide +kernel) table7 (by decide +kernel)

private theorem pair_2_0 : boundedIdx cert sideF sideG' 2 0 = true :=
  bounded_of_table cert sideF sideG' 2 0 7 tab7 (by decide +kernel) table7 (by decide +kernel)

private theorem pair_2_1 : boundedIdx cert sideF sideG' 2 1 = true :=
  bounded_of_table cert sideF sideG' 2 1 6 tab6 (by decide +kernel) table6 (by decide +kernel)

private theorem pair_2_2 : boundedIdx cert sideF sideG' 2 2 = true :=
  bounded_of_table cert sideF sideG' 2 2 7 tab7 (by decide +kernel) table7 (by decide +kernel)

private theorem pair_3_0 : boundedIdx cert sideF sideG' 3 0 = true :=
  bounded_of_table cert sideF sideG' 3 0 7 tab7 (by decide +kernel) table7 (by decide +kernel)

private theorem pair_3_1 : boundedIdx cert sideF sideG' 3 1 = true :=
  bounded_of_table cert sideF sideG' 3 1 6 tab6 (by decide +kernel) table6 (by decide +kernel)

private theorem pair_3_2 : boundedIdx cert sideF sideG' 3 2 = true :=
  bounded_of_table cert sideF sideG' 3 2 7 tab7 (by decide +kernel) table7 (by decide +kernel)

theorem marksG_011 : BoundedMarks cert sideF sideG' := by
  intro i hi j hj
  rw [lenF] at hi
  rw [lenG] at hj
  interval_cases i <;> interval_cases j
  exacts [pair_0_0, pair_0_1, pair_0_2, pair_1_0, pair_1_1, pair_1_2, pair_2_0, pair_2_1, pair_2_2, pair_3_0, pair_3_1, pair_3_2]

#print axioms marksG_011
end JSP773.Cert.TriH011
