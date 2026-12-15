import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 72…74 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 556721
kernel ops. -/
/-- Blocks 355…355: 248331 kernel ops. -/
theorem blkOKMiddle_72 :
    (((blockList certMiddle).drop 355).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 356…356: 163071 kernel ops. -/
theorem blkOKMiddle_73 :
    (((blockList certMiddle).drop 356).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 357…358: 145319 kernel ops. -/
theorem blkOKMiddle_74 :
    (((blockList certMiddle).drop 357).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

