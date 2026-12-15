import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 14…16 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 465009
kernel ops. -/
/-- Blocks 78…78: 235033 kernel ops. -/
theorem blkOKLow_14 :
    (((blockList certLow).drop 78).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 79…79: 119077 kernel ops. -/
theorem blkOKLow_15 :
    (((blockList certLow).drop 79).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 80…88: 110899 kernel ops. -/
theorem blkOKLow_16 :
    (((blockList certLow).drop 80).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

