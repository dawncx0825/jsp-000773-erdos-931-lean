import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 88…91 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 529762
kernel ops. -/
/-- Blocks 470…470: 240393 kernel ops. -/
theorem blkOKMiddle_88 :
    (((blockList certMiddle).drop 470).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 471…473: 133612 kernel ops. -/
theorem blkOKMiddle_89 :
    (((blockList certMiddle).drop 471).take 3).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 474…488: 147845 kernel ops. -/
theorem blkOKMiddle_90 :
    (((blockList certMiddle).drop 474).take 15).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 489…490: 7912 kernel ops. -/
theorem blkOKMiddle_91 :
    (((blockList certMiddle).drop 489).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

