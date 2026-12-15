import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 11…12 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 222903
kernel ops. -/
/-- Blocks 63…63: 109379 kernel ops. -/
theorem blkOKMiddle_11 :
    (((blockList certMiddle).drop 63).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 64…70: 113524 kernel ops. -/
theorem blkOKMiddle_12 :
    (((blockList certMiddle).drop 64).take 7).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

