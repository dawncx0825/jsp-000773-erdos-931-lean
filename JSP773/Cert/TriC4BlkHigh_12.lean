import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 44…47 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 579194
kernel ops. -/
/-- Blocks 316…316: 173023 kernel ops. -/
theorem blkOKHigh_44 :
    (((blockList certHigh).drop 316).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 317…317: 132803 kernel ops. -/
theorem blkOKHigh_45 :
    (((blockList certHigh).drop 317).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 318…320: 143646 kernel ops. -/
theorem blkOKHigh_46 :
    (((blockList certHigh).drop 318).take 3).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 321…333: 129722 kernel ops. -/
theorem blkOKHigh_47 :
    (((blockList certHigh).drop 321).take 13).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

