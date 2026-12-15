import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 17…20 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 533942
kernel ops. -/
/-- Blocks 81…85: 133101 kernel ops. -/
theorem blkOKHigh_17 :
    (((blockList certHigh).drop 81).take 5).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 86…87: 135943 kernel ops. -/
theorem blkOKHigh_18 :
    (((blockList certHigh).drop 86).take 2).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 88…93: 116761 kernel ops. -/
theorem blkOKHigh_19 :
    (((blockList certHigh).drop 88).take 6).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 94…100: 148137 kernel ops. -/
theorem blkOKHigh_20 :
    (((blockList certHigh).drop 94).take 7).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

