import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 34…37 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 589743
kernel ops. -/
/-- Blocks 218…218: 4267 kernel ops. -/
theorem blkOKLow_34 :
    (((blockList certLow).drop 218).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 219…219: 325095 kernel ops. -/
theorem blkOKLow_35 :
    (((blockList certLow).drop 219).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 220…221: 147098 kernel ops. -/
theorem blkOKLow_36 :
    (((blockList certLow).drop 220).take 2).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 222…229: 113283 kernel ops. -/
theorem blkOKLow_37 :
    (((blockList certLow).drop 222).take 8).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

