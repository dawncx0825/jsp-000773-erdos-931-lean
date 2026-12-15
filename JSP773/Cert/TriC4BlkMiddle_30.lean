import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 75…78 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 537797
kernel ops. -/
/-- Blocks 359…372: 85332 kernel ops. -/
theorem blkOKMiddle_75 :
    (((blockList certMiddle).drop 359).take 14).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 373…373: 174469 kernel ops. -/
theorem blkOKMiddle_76 :
    (((blockList certMiddle).drop 373).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 374…374: 142239 kernel ops. -/
theorem blkOKMiddle_77 :
    (((blockList certMiddle).drop 374).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 375…376: 135757 kernel ops. -/
theorem blkOKMiddle_78 :
    (((blockList certMiddle).drop 375).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

