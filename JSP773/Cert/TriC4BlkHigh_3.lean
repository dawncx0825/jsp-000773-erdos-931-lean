import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 10…12 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 518090
kernel ops. -/
/-- Blocks 66…66: 223948 kernel ops. -/
theorem blkOKHigh_10 :
    (((blockList certHigh).drop 66).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 67…67: 170298 kernel ops. -/
theorem blkOKHigh_11 :
    (((blockList certHigh).drop 67).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 68…68: 123844 kernel ops. -/
theorem blkOKHigh_12 :
    (((blockList certHigh).drop 68).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

