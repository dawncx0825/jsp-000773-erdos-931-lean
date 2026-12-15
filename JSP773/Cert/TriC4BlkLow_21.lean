import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 48…50 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 420629
kernel ops. -/
/-- Blocks 273…305: 147541 kernel ops. -/
theorem blkOKLow_48 :
    (((blockList certLow).drop 273).take 33).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 306…340: 149345 kernel ops. -/
theorem blkOKLow_49 :
    (((blockList certLow).drop 306).take 35).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 341…369: 123743 kernel ops. -/
theorem blkOKLow_50 :
    (((blockList certLow).drop 341).take 29).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

