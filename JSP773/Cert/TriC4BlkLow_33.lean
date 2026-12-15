import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 74…76 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 424844
kernel ops. -/
/-- Blocks 527…527: 200910 kernel ops. -/
theorem blkOKLow_74 :
    (((blockList certLow).drop 527).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 528…532: 146467 kernel ops. -/
theorem blkOKLow_75 :
    (((blockList certLow).drop 528).take 5).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 533…547: 77467 kernel ops. -/
theorem blkOKLow_76 :
    (((blockList certLow).drop 533).take 15).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

