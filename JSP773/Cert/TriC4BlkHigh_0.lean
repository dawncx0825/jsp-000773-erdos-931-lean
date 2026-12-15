import JSP773.Cert.TriC0TabHigh2
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 0…2 of `blockList certHigh` — the `marks` check of `triple-high`, two-sided
route, against the table hoisted at `capT = 10`.  Work in this module: 583649
kernel ops. -/
/-- Blocks 0…43: 115544 kernel ops. -/
theorem blkOKHigh_0 :
    ((blockList certHigh).take 44).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 44…44: 263601 kernel ops. -/
theorem blkOKHigh_1 :
    (((blockList certHigh).drop 44).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

/-- Blocks 45…45: 204504 kernel ops. -/
theorem blkOKHigh_2 :
    (((blockList certHigh).drop 45).take 1).all (blockOKA certHigh true LtabHigh2 10) = true := by
  decide +kernel

