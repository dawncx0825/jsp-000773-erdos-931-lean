import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 96…99 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 552852
kernel ops. -/
/-- Blocks 510…511: 146195 kernel ops. -/
theorem blkOKMiddle_96 :
    (((blockList certMiddle).drop 510).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 512…521: 149141 kernel ops. -/
theorem blkOKMiddle_97 :
    (((blockList certMiddle).drop 512).take 10).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 522…527: 146131 kernel ops. -/
theorem blkOKMiddle_98 :
    (((blockList certMiddle).drop 522).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 528…543: 111385 kernel ops. -/
theorem blkOKMiddle_99 :
    (((blockList certMiddle).drop 528).take 16).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

