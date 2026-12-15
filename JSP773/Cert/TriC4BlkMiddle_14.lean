import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 29…33 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 596409
kernel ops. -/
/-- Blocks 102…102: 112478 kernel ops. -/
theorem blkOKMiddle_29 :
    (((blockList certMiddle).drop 102).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 103…108: 128828 kernel ops. -/
theorem blkOKMiddle_30 :
    (((blockList certMiddle).drop 103).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 109…109: 85301 kernel ops. -/
theorem blkOKMiddle_31 :
    (((blockList certMiddle).drop 109).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 110…115: 142079 kernel ops. -/
theorem blkOKMiddle_32 :
    (((blockList certMiddle).drop 110).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 116…121: 127723 kernel ops. -/
theorem blkOKMiddle_33 :
    (((blockList certMiddle).drop 116).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

