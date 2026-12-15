import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 77…78 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 449880
kernel ops. -/
/-- Blocks 548…548: 445613 kernel ops. -/
theorem blkOKLow_77 :
    (((blockList certLow).drop 548).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

/-- Blocks 549…549: 4267 kernel ops. -/
theorem blkOKLow_78 :
    (((blockList certLow).drop 549).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

