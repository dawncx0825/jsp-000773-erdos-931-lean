import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 40…43 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 584197
kernel ops. -/
/-- Blocks 296…296: 219785 kernel ops. -/
theorem blkOKHigh_40 :
    (((blockList certHigh).drop 296).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 297…297: 158662 kernel ops. -/
theorem blkOKHigh_41 :
    (((blockList certHigh).drop 297).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 298…299: 136079 kernel ops. -/
theorem blkOKHigh_42 :
    (((blockList certHigh).drop 298).take 2).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 300…315: 69671 kernel ops. -/
theorem blkOKHigh_43 :
    (((blockList certHigh).drop 300).take 16).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

