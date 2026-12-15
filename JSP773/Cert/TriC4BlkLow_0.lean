import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 0…1 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 213350
kernel ops. -/
/-- Blocks 0…34: 149345 kernel ops. -/
theorem blkOKLow_0 :
    ((blockList certLow).take 35).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 35…49: 64005 kernel ops. -/
theorem blkOKLow_1 :
    (((blockList certLow).drop 35).take 15).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

