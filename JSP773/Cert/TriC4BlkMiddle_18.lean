import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 42…44 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 544780
kernel ops. -/
/-- Blocks 188…195: 144690 kernel ops. -/
theorem blkOKMiddle_42 :
    (((blockList certMiddle).drop 188).take 8).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 196…196: 396134 kernel ops. -/
theorem blkOKMiddle_43 :
    (((blockList certMiddle).drop 196).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 197…197: 3956 kernel ops. -/
theorem blkOKMiddle_44 :
    (((blockList certMiddle).drop 197).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

