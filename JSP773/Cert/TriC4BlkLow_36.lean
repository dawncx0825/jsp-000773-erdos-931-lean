import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 82…85 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 573401
kernel ops. -/
/-- Blocks 569…569: 225292 kernel ops. -/
theorem blkOKLow_82 :
    (((blockList certLow).drop 569).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 570…572: 114524 kernel ops. -/
theorem blkOKLow_83 :
    (((blockList certLow).drop 570).take 3).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 573…585: 118157 kernel ops. -/
theorem blkOKLow_84 :
    (((blockList certLow).drop 573).take 13).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 586…587: 115428 kernel ops. -/
theorem blkOKLow_85 :
    (((blockList certLow).drop 586).take 2).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

