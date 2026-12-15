import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 58…61 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 524764
kernel ops. -/
/-- Blocks 235…239: 146504 kernel ops. -/
theorem blkOKMiddle_58 :
    (((blockList certMiddle).drop 235).take 5).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 240…245: 97255 kernel ops. -/
theorem blkOKMiddle_59 :
    (((blockList certMiddle).drop 240).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 246…252: 133545 kernel ops. -/
theorem blkOKMiddle_60 :
    (((blockList certMiddle).drop 246).take 7).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 253…268: 147460 kernel ops. -/
theorem blkOKMiddle_61 :
    (((blockList certMiddle).drop 253).take 16).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

