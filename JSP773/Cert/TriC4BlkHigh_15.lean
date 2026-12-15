import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 55…58 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 542944
kernel ops. -/
/-- Blocks 437…438: 135429 kernel ops. -/
theorem blkOKHigh_55 :
    (((blockList certHigh).drop 437).take 2).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 439…453: 142590 kernel ops. -/
theorem blkOKHigh_56 :
    (((blockList certHigh).drop 439).take 15).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 454…465: 149338 kernel ops. -/
theorem blkOKHigh_57 :
    (((blockList certHigh).drop 454).take 12).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 466…479: 115587 kernel ops. -/
theorem blkOKHigh_58 :
    (((blockList certHigh).drop 466).take 14).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

