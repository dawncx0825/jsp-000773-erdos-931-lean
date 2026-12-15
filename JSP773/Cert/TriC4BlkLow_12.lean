import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 24…25 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 243219
kernel ops. -/
/-- Blocks 146…180: 149345 kernel ops. -/
theorem blkOKLow_24 :
    (((blockList certLow).drop 146).take 35).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 181…202: 93874 kernel ops. -/
theorem blkOKLow_25 :
    (((blockList certLow).drop 181).take 22).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

