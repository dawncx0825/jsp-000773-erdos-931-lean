import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 86…87 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 400090
kernel ops. -/
/-- Blocks 468…468: 396134 kernel ops. -/
theorem blkOKMiddle_86 :
    (((blockList certMiddle).drop 468).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 469…469: 3956 kernel ops. -/
theorem blkOKMiddle_87 :
    (((blockList certMiddle).drop 469).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

