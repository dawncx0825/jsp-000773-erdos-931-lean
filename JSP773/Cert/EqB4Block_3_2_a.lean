import JSP773.Cert.EqBTable4

/-! Block `3_2_a` of `tbl4_cert` (200 certificate equations), replayed on its own.
Each block is checked separately to bound the reduction cache. -/

namespace JSP773.EqB

set_option maxRecDepth 1000000 in
theorem blk_3_2_a : certBlkQ 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 3 2 1 1 = true := by decide +kernel

#print axioms blk_3_2_a

end JSP773.EqB
