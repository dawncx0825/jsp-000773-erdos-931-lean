import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 62…64 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 496069
kernel ops. -/
/-- Blocks 416…416: 225292 kernel ops. -/
theorem blkOKLow_62 :
    (((blockList certLow).drop 416).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 417…417: 124424 kernel ops. -/
theorem blkOKLow_63 :
    (((blockList certLow).drop 417).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 418…429: 146353 kernel ops. -/
theorem blkOKLow_64 :
    (((blockList certLow).drop 418).take 12).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

