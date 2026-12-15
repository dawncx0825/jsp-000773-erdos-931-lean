import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 52…54 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 481232
kernel ops. -/
/-- Blocks 416…416: 219785 kernel ops. -/
theorem blkOKHigh_52 :
    (((blockList certHigh).drop 416).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 417…419: 128894 kernel ops. -/
theorem blkOKHigh_53 :
    (((blockList certHigh).drop 417).take 3).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 420…436: 132553 kernel ops. -/
theorem blkOKHigh_54 :
    (((blockList certHigh).drop 420).take 17).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

