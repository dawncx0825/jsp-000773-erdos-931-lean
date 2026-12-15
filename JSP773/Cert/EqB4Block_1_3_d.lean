import JSP773.Cert.EqBTable4

/-! Block `1_3_d` of `tbl4_cert` (146 certificate equations), replayed on its own.
Each block is checked separately to bound the reduction cache. -/

namespace JSP773.EqB

set_option maxRecDepth 1000000 in
theorem blk_1_3_d : (List.range' 3 8).all (certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 1 3) = true := by decide +kernel

#print axioms blk_1_3_d

end JSP773.EqB
