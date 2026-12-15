import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 6…7 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 199636
kernel ops. -/
/-- Blocks 54…55: 147194 kernel ops. -/
theorem blkOKLow_6 :
    (((blockList certLow).drop 54).take 2).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 56…63: 52442 kernel ops. -/
theorem blkOKLow_7 :
    (((blockList certLow).drop 56).take 8).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

