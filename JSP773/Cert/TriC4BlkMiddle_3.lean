import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 4…6 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 520830
kernel ops. -/
/-- Blocks 49…49: 241742 kernel ops. -/
theorem blkOKMiddle_4 :
    (((blockList certMiddle).drop 49).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 50…50: 137623 kernel ops. -/
theorem blkOKMiddle_5 :
    (((blockList certMiddle).drop 50).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 51…58: 141465 kernel ops. -/
theorem blkOKMiddle_6 :
    (((blockList certMiddle).drop 51).take 8).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

