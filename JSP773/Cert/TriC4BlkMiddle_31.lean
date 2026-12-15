import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 79…83 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 571947
kernel ops. -/
/-- Blocks 377…387: 75643 kernel ops. -/
theorem blkOKMiddle_79 :
    (((blockList certMiddle).drop 377).take 11).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 388…388: 95058 kernel ops. -/
theorem blkOKMiddle_80 :
    (((blockList certMiddle).drop 388).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 389…390: 133097 kernel ops. -/
theorem blkOKMiddle_81 :
    (((blockList certMiddle).drop 389).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 391…399: 118647 kernel ops. -/
theorem blkOKMiddle_82 :
    (((blockList certMiddle).drop 391).take 9).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 400…411: 149502 kernel ops. -/
theorem blkOKMiddle_83 :
    (((blockList certMiddle).drop 400).take 12).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

