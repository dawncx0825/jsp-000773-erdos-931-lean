import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 16…18 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 333743
kernel ops. -/
/-- Blocks 74…74: 153313 kernel ops. -/
theorem blkOKMiddle_16 :
    (((blockList certMiddle).drop 74).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 75…76: 134775 kernel ops. -/
theorem blkOKMiddle_17 :
    (((blockList certMiddle).drop 75).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 77…81: 45655 kernel ops. -/
theorem blkOKMiddle_18 :
    (((blockList certMiddle).drop 77).take 5).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

