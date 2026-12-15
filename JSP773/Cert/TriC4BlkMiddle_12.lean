import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 21…24 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 576102
kernel ops. -/
/-- Blocks 84…84: 163071 kernel ops. -/
theorem blkOKMiddle_21 :
    (((blockList certMiddle).drop 84).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 85…86: 145319 kernel ops. -/
theorem blkOKMiddle_22 :
    (((blockList certMiddle).drop 85).take 2).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 87…91: 49728 kernel ops. -/
theorem blkOKMiddle_23 :
    (((blockList certMiddle).drop 87).take 5).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 92…92: 217984 kernel ops. -/
theorem blkOKMiddle_24 :
    (((blockList certMiddle).drop 92).take 1).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

