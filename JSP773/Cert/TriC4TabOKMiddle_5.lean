import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 26…31 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 582629 entry-steps. -/
/-- `B_k` 210…213: 118991 entry-steps. -/
theorem tabOKMiddle_26 : (LtabMiddle.drop 210).take 4 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 210).take 4) := by
  decide +kernel

/-- `B_k` 214…216: 99127 entry-steps. -/
theorem tabOKMiddle_27 : (LtabMiddle.drop 214).take 3 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 214).take 3) := by
  decide +kernel

/-- `B_k` 217…218: 83807 entry-steps. -/
theorem tabOKMiddle_28 : (LtabMiddle.drop 217).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 217).take 2) := by
  decide +kernel

/-- `B_k` 219…220: 87529 entry-steps. -/
theorem tabOKMiddle_29 : (LtabMiddle.drop 219).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 219).take 2) := by
  decide +kernel

/-- `B_k` 221…222: 98420 entry-steps. -/
theorem tabOKMiddle_30 : (LtabMiddle.drop 221).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 221).take 2) := by
  decide +kernel

/-- `B_k` 223…224: 94755 entry-steps. -/
theorem tabOKMiddle_31 : (LtabMiddle.drop 223).take 2 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 223).take 2) := by
  decide +kernel

