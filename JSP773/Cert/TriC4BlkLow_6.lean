import JSP773.Cert.TriC4TabLow
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 9…9 of `blockList certLow` — the `marks` check of `triple-low`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 407337
kernel ops. -/
/-- Blocks 65…65: 407337 kernel ops. -/
theorem blkOKLow_9 :
    (((blockList certLow).drop 65).take 1).all (blockOKA certLow true LtabLow 11) = true := by
  decide +kernel

