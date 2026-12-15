import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 68…71 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 584781
kernel ops. -/
/-- Blocks 335…335: 109379 kernel ops. -/
theorem blkOKMiddle_68 :
    (((blockList certMiddle).drop 335).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 336…351: 149128 kernel ops. -/
theorem blkOKMiddle_69 :
    (((blockList certMiddle).drop 336).take 16).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 352…353: 7912 kernel ops. -/
theorem blkOKMiddle_70 :
    (((blockList certMiddle).drop 352).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 354…354: 318362 kernel ops. -/
theorem blkOKMiddle_71 :
    (((blockList certMiddle).drop 354).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

