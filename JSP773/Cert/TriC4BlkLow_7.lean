import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 10…12 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 437006
kernel ops. -/
/-- Blocks 66…66: 221647 kernel ops. -/
theorem blkOKLow_10 :
    (((blockList certLow).drop 66).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 67…67: 110849 kernel ops. -/
theorem blkOKLow_11 :
    (((blockList certLow).drop 67).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 68…76: 104510 kernel ops. -/
theorem blkOKLow_12 :
    (((blockList certLow).drop 68).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

