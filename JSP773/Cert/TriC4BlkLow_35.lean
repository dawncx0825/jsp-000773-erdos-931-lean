import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 79…81 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 441221
kernel ops. -/
/-- Blocks 550…550: 212202 kernel ops. -/
theorem blkOKLow_79 :
    (((blockList certLow).drop 550).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 551…553: 108155 kernel ops. -/
theorem blkOKLow_80 :
    (((blockList certLow).drop 551).take 3).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 554…568: 120864 kernel ops. -/
theorem blkOKLow_81 :
    (((blockList certLow).drop 554).take 15).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

