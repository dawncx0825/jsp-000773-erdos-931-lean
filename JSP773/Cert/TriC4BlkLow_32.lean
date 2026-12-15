import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 71…73 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 431845
kernel ops. -/
/-- Blocks 524…524: 4267 kernel ops. -/
theorem blkOKLow_71 :
    (((blockList certLow).drop 524).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 525…525: 423311 kernel ops. -/
theorem blkOKLow_72 :
    (((blockList certLow).drop 525).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 526…526: 4267 kernel ops. -/
theorem blkOKLow_73 :
    (((blockList certLow).drop 526).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

