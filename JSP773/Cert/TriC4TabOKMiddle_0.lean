import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 0…4 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 569618 entry-steps. -/
/-- `B_k` 0…52: 115633 entry-steps. -/
theorem tabOKMiddle_0 : LtabMiddle.take 53 =
    expandAll true certMiddle.shF certMiddle.shG 11 (certMiddle.jets.take 53) := by
  decide +kernel

/-- `B_k` 53…75: 115520 entry-steps. -/
theorem tabOKMiddle_1 : (LtabMiddle.drop 53).take 23 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 53).take 23) := by
  decide +kernel

/-- `B_k` 76…87: 113885 entry-steps. -/
theorem tabOKMiddle_2 : (LtabMiddle.drop 76).take 12 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 76).take 12) := by
  decide +kernel

/-- `B_k` 88…101: 117894 entry-steps. -/
theorem tabOKMiddle_3 : (LtabMiddle.drop 88).take 14 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 88).take 14) := by
  decide +kernel

/-- `B_k` 102…112: 106686 entry-steps. -/
theorem tabOKMiddle_4 : (LtabMiddle.drop 102).take 11 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 102).take 11) := by
  decide +kernel

