import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 86…87 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 264588
kernel ops. -/
/-- Blocks 588…598: 114954 kernel ops. -/
theorem blkOKLow_86 :
    (((blockList certLow).drop 588).take 11).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 599…611: 149634 kernel ops. -/
theorem blkOKLow_87 :
    (((blockList certLow).drop 599).take 13).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

