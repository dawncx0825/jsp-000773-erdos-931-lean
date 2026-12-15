import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 14…15 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 553775
kernel ops. -/
/-- Blocks 72…72: 313034 kernel ops. -/
theorem blkOKMiddle_14 :
    (((blockList certMiddle).drop 72).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 73…73: 240741 kernel ops. -/
theorem blkOKMiddle_15 :
    (((blockList certMiddle).drop 73).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

