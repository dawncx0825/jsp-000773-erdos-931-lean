import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 13…13 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 403910
kernel ops. -/
/-- Blocks 71…71: 403910 kernel ops. -/
theorem blkOKMiddle_13 :
    (((blockList certMiddle).drop 71).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

