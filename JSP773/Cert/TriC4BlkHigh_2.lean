import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 6…9 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 557937
kernel ops. -/
/-- Blocks 56…56: 219785 kernel ops. -/
theorem blkOKHigh_6 :
    (((blockList certHigh).drop 56).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 57…57: 158662 kernel ops. -/
theorem blkOKHigh_7 :
    (((blockList certHigh).drop 57).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 58…59: 136079 kernel ops. -/
theorem blkOKHigh_8 :
    (((blockList certHigh).drop 58).take 2).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 60…65: 43411 kernel ops. -/
theorem blkOKHigh_9 :
    (((blockList certHigh).drop 60).take 6).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

