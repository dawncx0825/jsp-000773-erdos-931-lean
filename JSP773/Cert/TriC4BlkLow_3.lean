import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 4…5 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 593343
kernel ops. -/
/-- Blocks 52…52: 386110 kernel ops. -/
theorem blkOKLow_4 :
    (((blockList certLow).drop 52).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 53…53: 207233 kernel ops. -/
theorem blkOKLow_5 :
    (((blockList certLow).drop 53).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

