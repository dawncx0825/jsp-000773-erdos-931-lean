import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 5…9 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 544341 entry-steps. -/
/-- `B_k` 113…120: 112436 entry-steps. -/
theorem tabOKMiddle_5 : (LtabMiddle.drop 113).take 8 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 113).take 8) := by
  decide +kernel

/-- `B_k` 121…127: 105239 entry-steps. -/
theorem tabOKMiddle_6 : (LtabMiddle.drop 121).take 7 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 121).take 7) := by
  decide +kernel

/-- `B_k` 128…134: 110143 entry-steps. -/
theorem tabOKMiddle_7 : (LtabMiddle.drop 128).take 7 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 128).take 7) := by
  decide +kernel

/-- `B_k` 135…142: 109870 entry-steps. -/
theorem tabOKMiddle_8 : (LtabMiddle.drop 135).take 8 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 135).take 8) := by
  decide +kernel

/-- `B_k` 143…149: 106653 entry-steps. -/
theorem tabOKMiddle_9 : (LtabMiddle.drop 143).take 7 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 143).take 7) := by
  decide +kernel

