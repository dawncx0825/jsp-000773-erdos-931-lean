import JSP773.Cert.EqBTable4

/-! Block `1_3_b` of `tbl4_cert` (168 certificate equations), replayed on its own.
Each block is checked separately to bound the reduction cache. -/

namespace JSP773.EqB

set_option maxRecDepth 1000000 in
theorem blk_1_3_b : (List.range' 2 9).all (certBlkQ 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 1 3 1) = true := by decide +kernel

#print axioms blk_1_3_b

end JSP773.EqB
