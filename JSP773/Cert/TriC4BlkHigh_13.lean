import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 48…51 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 505432
kernel ops. -/
/-- Blocks 334…338: 148897 kernel ops. -/
theorem blkOKHigh_48 :
    (((blockList certHigh).drop 334).take 5).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 339…353: 149015 kernel ops. -/
theorem blkOKHigh_49 :
    (((blockList certHigh).drop 339).take 15).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 354…393: 149748 kernel ops. -/
theorem blkOKHigh_50 :
    (((blockList certHigh).drop 354).take 40).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 394…415: 57772 kernel ops. -/
theorem blkOKHigh_51 :
    (((blockList certHigh).drop 394).take 22).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

