import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 20…23 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 535407
kernel ops. -/
/-- Blocks 100…100: 134333 kernel ops. -/
theorem blkOKLow_20 :
    (((blockList certLow).drop 100).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 101…109: 123298 kernel ops. -/
theorem blkOKLow_21 :
    (((blockList certLow).drop 101).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 110…118: 128976 kernel ops. -/
theorem blkOKLow_22 :
    (((blockList certLow).drop 110).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 119…145: 148800 kernel ops. -/
theorem blkOKLow_23 :
    (((blockList certLow).drop 119).take 27).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

