import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 38…39 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 434423
kernel ops. -/
/-- Blocks 230…230: 430156 kernel ops. -/
theorem blkOKLow_38 :
    (((blockList certLow).drop 230).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 231…231: 4267 kernel ops. -/
theorem blkOKLow_39 :
    (((blockList certLow).drop 231).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

