import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 9…10 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 494646
kernel ops. -/
/-- Blocks 61…61: 303358 kernel ops. -/
theorem blkOKMiddle_9 :
    (((blockList certMiddle).drop 61).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 62…62: 191288 kernel ops. -/
theorem blkOKMiddle_10 :
    (((blockList certMiddle).drop 62).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

