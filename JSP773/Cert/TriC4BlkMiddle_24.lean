import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 62…63 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 245272
kernel ops. -/
/-- Blocks 269…305: 146372 kernel ops. -/
theorem blkOKMiddle_62 :
    (((blockList certMiddle).drop 269).take 37).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 306…330: 98900 kernel ops. -/
theorem blkOKMiddle_63 :
    (((blockList certMiddle).drop 306).take 25).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

