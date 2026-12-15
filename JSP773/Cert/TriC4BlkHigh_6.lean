import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 21…24 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 540360
kernel ops. -/
/-- Blocks 101…116: 149679 kernel ops. -/
theorem blkOKHigh_21 :
    (((blockList certHigh).drop 101).take 16).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 117…163: 124454 kernel ops. -/
theorem blkOKHigh_22 :
    (((blockList certHigh).drop 117).take 47).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 164…164: 263601 kernel ops. -/
theorem blkOKHigh_23 :
    (((blockList certHigh).drop 164).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 165…165: 2626 kernel ops. -/
theorem blkOKHigh_24 :
    (((blockList certHigh).drop 165).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

