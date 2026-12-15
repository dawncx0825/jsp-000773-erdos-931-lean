import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 53…54 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 474036
kernel ops. -/
/-- Blocks 372…372: 308437 kernel ops. -/
theorem blkOKLow_53 :
    (((blockList certLow).drop 372).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 373…373: 165599 kernel ops. -/
theorem blkOKLow_54 :
    (((blockList certLow).drop 373).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

