import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 92…95 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 546612
kernel ops. -/
/-- Blocks 491…491: 248331 kernel ops. -/
theorem blkOKMiddle_92 :
    (((blockList certMiddle).drop 491).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 492…494: 141861 kernel ops. -/
theorem blkOKMiddle_93 :
    (((blockList certMiddle).drop 492).take 3).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 495…507: 148508 kernel ops. -/
theorem blkOKMiddle_94 :
    (((blockList certMiddle).drop 495).take 13).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 508…509: 7912 kernel ops. -/
theorem blkOKMiddle_95 :
    (((blockList certMiddle).drop 508).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

