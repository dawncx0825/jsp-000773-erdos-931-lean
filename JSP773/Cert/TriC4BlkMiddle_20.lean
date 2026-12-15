import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 48…50 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 511269
kernel ops. -/
/-- Blocks 208…208: 313034 kernel ops. -/
theorem blkOKMiddle_48 :
    (((blockList certMiddle).drop 208).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 209…209: 3956 kernel ops. -/
theorem blkOKMiddle_49 :
    (((blockList certMiddle).drop 209).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 210…210: 194279 kernel ops. -/
theorem blkOKMiddle_50 :
    (((blockList certMiddle).drop 210).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

