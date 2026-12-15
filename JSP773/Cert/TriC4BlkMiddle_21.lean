import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 51…53 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 465133
kernel ops. -/
/-- Blocks 211…213: 115037 kernel ops. -/
theorem blkOKMiddle_51 :
    (((blockList certMiddle).drop 211).take 3).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 214…218: 101765 kernel ops. -/
theorem blkOKMiddle_52 :
    (((blockList certMiddle).drop 214).take 5).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 219…219: 248331 kernel ops. -/
theorem blkOKMiddle_53 :
    (((blockList certMiddle).drop 219).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

