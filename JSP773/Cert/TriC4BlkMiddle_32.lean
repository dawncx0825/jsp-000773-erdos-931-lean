import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 84…85 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 221536
kernel ops. -/
/-- Blocks 412…448: 146372 kernel ops. -/
theorem blkOKMiddle_84 :
    (((blockList certMiddle).drop 412).take 37).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 449…467: 75164 kernel ops. -/
theorem blkOKMiddle_85 :
    (((blockList certMiddle).drop 449).take 19).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

