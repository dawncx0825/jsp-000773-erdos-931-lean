import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 58…61 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 588491
kernel ops. -/
/-- Blocks 396…396: 261025 kernel ops. -/
theorem blkOKLow_58 :
    (((blockList certLow).drop 396).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 397…397: 142831 kernel ops. -/
theorem blkOKLow_59 :
    (((blockList certLow).drop 397).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 398…406: 146232 kernel ops. -/
theorem blkOKLow_60 :
    (((blockList certLow).drop 398).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 407…415: 38403 kernel ops. -/
theorem blkOKLow_61 :
    (((blockList certLow).drop 407).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

