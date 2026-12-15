import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 3…5 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 518230
kernel ops. -/
/-- Blocks 46…46: 115314 kernel ops. -/
theorem blkOKHigh_3 :
    (((blockList certHigh).drop 46).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 47…54: 114429 kernel ops. -/
theorem blkOKHigh_4 :
    (((blockList certHigh).drop 47).take 8).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 55…55: 288487 kernel ops. -/
theorem blkOKHigh_5 :
    (((blockList certHigh).drop 55).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

