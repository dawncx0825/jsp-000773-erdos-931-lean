import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 37…39 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 550823
kernel ops. -/
/-- Blocks 221…251: 149418 kernel ops. -/
theorem blkOKHigh_37 :
    (((blockList certHigh).drop 221).take 31).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 252…294: 112918 kernel ops. -/
theorem blkOKHigh_38 :
    (((blockList certHigh).drop 252).take 43).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 295…295: 288487 kernel ops. -/
theorem blkOKHigh_39 :
    (((blockList certHigh).drop 295).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

