import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 40…42 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 577591
kernel ops. -/
/-- Blocks 232…232: 187667 kernel ops. -/
theorem blkOKLow_40 :
    (((blockList certLow).drop 232).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 233…241: 142599 kernel ops. -/
theorem blkOKLow_41 :
    (((blockList certLow).drop 233).take 9).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 242…242: 247325 kernel ops. -/
theorem blkOKLow_42 :
    (((blockList certLow).drop 242).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

