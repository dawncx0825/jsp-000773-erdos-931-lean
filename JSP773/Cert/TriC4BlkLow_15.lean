import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 30…32 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 447325
kernel ops. -/
/-- Blocks 207…207: 247596 kernel ops. -/
theorem blkOKLow_30 :
    (((blockList certLow).drop 207).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 208…210: 117607 kernel ops. -/
theorem blkOKLow_31 :
    (((blockList certLow).drop 208).take 3).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 211…216: 82122 kernel ops. -/
theorem blkOKLow_32 :
    (((blockList certLow).drop 211).take 6).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

