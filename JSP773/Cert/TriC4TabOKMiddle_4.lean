import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 20…25 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 563162 entry-steps. -/
/-- `B_k` 196…197: 84095 entry-steps. -/
theorem tabOKMiddle_20 : (LtabMiddle.drop 196).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 196).take 2) := by
  decide +kernel

/-- `B_k` 198…200: 118999 entry-steps. -/
theorem tabOKMiddle_21 : (LtabMiddle.drop 198).take 3 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 198).take 3) := by
  decide +kernel

/-- `B_k` 201…202: 87422 entry-steps. -/
theorem tabOKMiddle_22 : (LtabMiddle.drop 201).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 201).take 2) := by
  decide +kernel

/-- `B_k` 203…204: 88638 entry-steps. -/
theorem tabOKMiddle_23 : (LtabMiddle.drop 203).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 203).take 2) := by
  decide +kernel

/-- `B_k` 205…206: 81641 entry-steps. -/
theorem tabOKMiddle_24 : (LtabMiddle.drop 205).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 205).take 2) := by
  decide +kernel

/-- `B_k` 207…209: 102367 entry-steps. -/
theorem tabOKMiddle_25 : (LtabMiddle.drop 207).take 3 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 207).take 3) := by
  decide +kernel

