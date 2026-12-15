import JSP773.Cert.TriC0TabHigh2
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 20…20 of the hoisted expansion table of `triple-high` (task T15).
Work in this module: 117388 entry-steps. -/
/-- `B_k` 199…202: 117388 entry-steps. -/
theorem tabOKHigh_20 : (LtabHigh2.drop 199).take 4 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 199).take 4) := by
  decide +kernel

