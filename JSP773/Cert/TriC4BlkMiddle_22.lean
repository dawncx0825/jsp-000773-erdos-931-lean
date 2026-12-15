import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 54…57 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 578111
kernel ops. -/
/-- Blocks 220…222: 141861 kernel ops. -/
theorem blkOKMiddle_54 :
    (((blockList certMiddle).drop 220).take 3).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 223…228: 120816 kernel ops. -/
theorem blkOKMiddle_55 :
    (((blockList certMiddle).drop 223).take 6).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 229…229: 172743 kernel ops. -/
theorem blkOKMiddle_56 :
    (((blockList certMiddle).drop 229).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 230…234: 142691 kernel ops. -/
theorem blkOKMiddle_57 :
    (((blockList certMiddle).drop 230).take 5).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

