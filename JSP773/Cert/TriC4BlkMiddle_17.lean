import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 39…41 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 460953
kernel ops. -/
/-- Blocks 185…185: 303358 kernel ops. -/
theorem blkOKMiddle_39 :
    (((blockList certMiddle).drop 185).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 186…186: 3956 kernel ops. -/
theorem blkOKMiddle_40 :
    (((blockList certMiddle).drop 186).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 187…187: 153639 kernel ops. -/
theorem blkOKMiddle_41 :
    (((blockList certMiddle).drop 187).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

