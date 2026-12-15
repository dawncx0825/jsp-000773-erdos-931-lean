import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 66…67 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 494646
kernel ops. -/
/-- Blocks 333…333: 303358 kernel ops. -/
theorem blkOKMiddle_66 :
    (((blockList certMiddle).drop 333).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 334…334: 191288 kernel ops. -/
theorem blkOKMiddle_67 :
    (((blockList certMiddle).drop 334).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

