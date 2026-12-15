import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 43…47 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 564489
kernel ops. -/
/-- Blocks 243…246: 146760 kernel ops. -/
theorem blkOKLow_43 :
    (((blockList certLow).drop 243).take 4).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 247…252: 37099 kernel ops. -/
theorem blkOKLow_44 :
    (((blockList certLow).drop 247).take 6).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 253…254: 138600 kernel ops. -/
theorem blkOKLow_45 :
    (((blockList certLow).drop 253).take 2).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 255…262: 93483 kernel ops. -/
theorem blkOKLow_46 :
    (((blockList certLow).drop 255).take 8).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 263…272: 148547 kernel ops. -/
theorem blkOKLow_47 :
    (((blockList certLow).drop 263).take 10).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

