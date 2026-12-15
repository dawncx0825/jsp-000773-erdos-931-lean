import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 45…47 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 486246
kernel ops. -/
/-- Blocks 198…198: 240393 kernel ops. -/
theorem blkOKMiddle_45 :
    (((blockList certMiddle).drop 198).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 199…201: 133612 kernel ops. -/
theorem blkOKMiddle_46 :
    (((blockList certMiddle).drop 199).take 3).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 202…207: 112241 kernel ops. -/
theorem blkOKMiddle_47 :
    (((blockList certMiddle).drop 202).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

