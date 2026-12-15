import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 19…20 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 566693
kernel ops. -/
/-- Blocks 82…82: 318362 kernel ops. -/
theorem blkOKMiddle_19 :
    (((blockList certMiddle).drop 82).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 83…83: 248331 kernel ops. -/
theorem blkOKMiddle_20 :
    (((blockList certMiddle).drop 83).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

