import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 28…32 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 591981
kernel ops. -/
/-- Blocks 177…179: 128894 kernel ops. -/
theorem blkOKHigh_28 :
    (((blockList certHigh).drop 177).take 3).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 180…186: 106293 kernel ops. -/
theorem blkOKHigh_29 :
    (((blockList certHigh).drop 180).take 7).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 187…187: 170298 kernel ops. -/
theorem blkOKHigh_30 :
    (((blockList certHigh).drop 187).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 188…190: 103545 kernel ops. -/
theorem blkOKHigh_31 :
    (((blockList certHigh).drop 188).take 3).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 191…196: 82951 kernel ops. -/
theorem blkOKHigh_32 :
    (((blockList certHigh).drop 191).take 6).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

