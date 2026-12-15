import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 15…19 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 547720 entry-steps. -/
/-- `B_k` 172…177: 115436 entry-steps. -/
theorem tabOKMiddle_15 : (LtabMiddle.drop 172).take 6 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 172).take 6) := by
  decide +kernel

/-- `B_k` 178…182: 109533 entry-steps. -/
theorem tabOKMiddle_16 : (LtabMiddle.drop 178).take 5 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 178).take 5) := by
  decide +kernel

/-- `B_k` 183…187: 113900 entry-steps. -/
theorem tabOKMiddle_17 : (LtabMiddle.drop 183).take 5 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 183).take 5) := by
  decide +kernel

/-- `B_k` 188…191: 119911 entry-steps. -/
theorem tabOKMiddle_18 : (LtabMiddle.drop 188).take 4 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 188).take 4) := by
  decide +kernel

/-- `B_k` 192…195: 88940 entry-steps. -/
theorem tabOKMiddle_19 : (LtabMiddle.drop 192).take 4 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 192).take 4) := by
  decide +kernel

