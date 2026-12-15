import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 55…56 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 213061
kernel ops. -/
/-- Blocks 374…379: 149056 kernel ops. -/
theorem blkOKLow_55 :
    (((blockList certLow).drop 374).take 6).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 380…394: 64005 kernel ops. -/
theorem blkOKLow_56 :
    (((blockList certLow).drop 380).take 15).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

