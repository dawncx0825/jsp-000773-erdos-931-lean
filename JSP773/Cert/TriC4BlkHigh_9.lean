import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 33…36 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 518485
kernel ops. -/
/-- Blocks 197…198: 135429 kernel ops. -/
theorem blkOKHigh_33 :
    (((blockList certHigh).drop 197).take 2).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 199…205: 121582 kernel ops. -/
theorem blkOKHigh_34 :
    (((blockList certHigh).drop 199).take 7).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 206…209: 133173 kernel ops. -/
theorem blkOKHigh_35 :
    (((blockList certHigh).drop 206).take 4).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 210…220: 128301 kernel ops. -/
theorem blkOKHigh_36 :
    (((blockList certHigh).drop 210).take 11).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

