import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 65…68 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 561354
kernel ops. -/
/-- Blocks 430…433: 123962 kernel ops. -/
theorem blkOKLow_65 :
    (((blockList certLow).drop 430).take 4).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 434…445: 138068 kernel ops. -/
theorem blkOKLow_66 :
    (((blockList certLow).drop 434).take 12).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 446…456: 149979 kernel ops. -/
theorem blkOKLow_67 :
    (((blockList certLow).drop 446).take 11).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 457…491: 149345 kernel ops. -/
theorem blkOKLow_68 :
    (((blockList certLow).drop 457).take 35).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

