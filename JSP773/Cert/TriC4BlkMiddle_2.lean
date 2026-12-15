import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 3…3 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 384102
kernel ops. -/
/-- Blocks 48…48: 384102 kernel ops. -/
theorem blkOKMiddle_3 :
    (((blockList certMiddle).drop 48).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

