import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 27…29 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 539332
kernel ops. -/
/-- Blocks 204…204: 4267 kernel ops. -/
theorem blkOKLow_27 :
    (((blockList certLow).drop 204).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 205…205: 530798 kernel ops. -/
theorem blkOKLow_28 :
    (((blockList certLow).drop 205).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 206…206: 4267 kernel ops. -/
theorem blkOKLow_29 :
    (((blockList certLow).drop 206).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

