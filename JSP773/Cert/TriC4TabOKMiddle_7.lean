import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 38…38 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 53344 entry-steps. -/
/-- `B_k` 237…237: 53344 entry-steps. -/
theorem tabOKMiddle_38 : (LtabMiddle.drop 237).take 1 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 237).take 1) := by
  decide +kernel

