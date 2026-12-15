import JSP773.Cert.TriC4TabMiddle
import JSP773.TriC4Chk
set_option maxRecDepth 8000000
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4

/-! Blocks 34…36 of `blockList certMiddle` — the `marks` check of `triple-middle`, two-sided
route, against the table hoisted at `capT = 11`.  Work in this module: 313378
kernel ops. -/
/-- Blocks 122…140: 147226 kernel ops. -/
theorem blkOKMiddle_34 :
    (((blockList certMiddle).drop 122).take 19).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 141…177: 146372 kernel ops. -/
theorem blkOKMiddle_35 :
    (((blockList certMiddle).drop 141).take 37).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

/-- Blocks 178…182: 19780 kernel ops. -/
theorem blkOKMiddle_36 :
    (((blockList certMiddle).drop 178).take 5).all (blockOKA certMiddle true LtabMiddle 11) = true := by
  decide +kernel

