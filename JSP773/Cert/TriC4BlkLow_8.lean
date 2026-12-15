import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 13…13 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 430156
kernel ops. -/
/-- Blocks 77…77: 430156 kernel ops. -/
theorem blkOKLow_13 :
    (((blockList certLow).drop 77).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

