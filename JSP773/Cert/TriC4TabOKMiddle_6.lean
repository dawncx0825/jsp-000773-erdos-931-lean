import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 32…37 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 590374 entry-steps. -/
/-- `B_k` 225…226: 101949 entry-steps. -/
theorem tabOKMiddle_32 : (LtabMiddle.drop 225).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 225).take 2) := by
  decide +kernel

/-- `B_k` 227…228: 114481 entry-steps. -/
theorem tabOKMiddle_33 : (LtabMiddle.drop 227).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 227).take 2) := by
  decide +kernel

/-- `B_k` 229…230: 105730 entry-steps. -/
theorem tabOKMiddle_34 : (LtabMiddle.drop 229).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 229).take 2) := by
  decide +kernel

/-- `B_k` 231…232: 92990 entry-steps. -/
theorem tabOKMiddle_35 : (LtabMiddle.drop 231).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 231).take 2) := by
  decide +kernel

/-- `B_k` 233…234: 78682 entry-steps. -/
theorem tabOKMiddle_36 : (LtabMiddle.drop 233).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 233).take 2) := by
  decide +kernel

/-- `B_k` 235…236: 96542 entry-steps. -/
theorem tabOKMiddle_37 : (LtabMiddle.drop 235).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 235).take 2) := by
  decide +kernel

