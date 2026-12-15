import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 17…19 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 491495
kernel ops. -/
/-- Blocks 89…89: 247325 kernel ops. -/
theorem blkOKLow_17 :
    (((blockList certLow).drop 89).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 90…90: 126945 kernel ops. -/
theorem blkOKLow_18 :
    (((blockList certLow).drop 90).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 91…99: 117225 kernel ops. -/
theorem blkOKLow_19 :
    (((blockList certLow).drop 91).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

