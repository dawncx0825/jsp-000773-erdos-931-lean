import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 13…16 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 591279
kernel ops. -/
/-- Blocks 69…75: 141807 kernel ops. -/
theorem blkOKHigh_13 :
    (((blockList certHigh).drop 69).take 7).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 76…76: 173023 kernel ops. -/
theorem blkOKHigh_14 :
    (((blockList certHigh).drop 76).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 77…77: 132803 kernel ops. -/
theorem blkOKHigh_15 :
    (((blockList certHigh).drop 77).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 78…80: 143646 kernel ops. -/
theorem blkOKHigh_16 :
    (((blockList certHigh).drop 78).take 3).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

