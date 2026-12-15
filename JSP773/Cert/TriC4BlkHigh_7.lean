import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 25…27 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 508287
kernel ops. -/
/-- Blocks 166…166: 158662 kernel ops. -/
theorem blkOKHigh_25 :
    (((blockList certHigh).drop 166).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 167…175: 129840 kernel ops. -/
theorem blkOKHigh_26 :
    (((blockList certHigh).drop 167).take 9).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 176…176: 219785 kernel ops. -/
theorem blkOKHigh_27 :
    (((blockList certHigh).drop 176).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

