import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 25…28 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 532139
kernel ops. -/
/-- Blocks 93…93: 172743 kernel ops. -/
theorem blkOKMiddle_25 :
    (((blockList certMiddle).drop 93).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 94…94: 103479 kernel ops. -/
theorem blkOKMiddle_26 :
    (((blockList certMiddle).drop 94).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 95…100: 115694 kernel ops. -/
theorem blkOKMiddle_27 :
    (((blockList certMiddle).drop 95).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 101…101: 140223 kernel ops. -/
theorem blkOKMiddle_28 :
    (((blockList certMiddle).drop 101).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

