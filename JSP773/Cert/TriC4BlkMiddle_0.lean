import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 0…1 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 185932
kernel ops. -/
/-- Blocks 0…36: 146372 kernel ops. -/
theorem blkOKMiddle_0 :
    ((blockList certMiddle).take 37).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 37…46: 39560 kernel ops. -/
theorem blkOKMiddle_1 :
    (((blockList certMiddle).drop 37).take 10).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

