import JSP773.Cert.TriC0TabHigh2
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 5…9 of the hoisted expansion table of `triple-high` (task T15).
Work in this module: 568449 entry-steps. -/
/-- `B_k` 118…127: 114561 entry-steps. -/
theorem tabOKHigh_5 : (LtabHigh2.drop 118).take 10 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 118).take 10) := by
  decide +kernel

/-- `B_k` 128…136: 117414 entry-steps. -/
theorem tabOKHigh_6 : (LtabHigh2.drop 128).take 9 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 128).take 9) := by
  decide +kernel

/-- `B_k` 137…144: 112434 entry-steps. -/
theorem tabOKHigh_7 : (LtabHigh2.drop 137).take 8 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 137).take 8) := by
  decide +kernel

/-- `B_k` 145…150: 105976 entry-steps. -/
theorem tabOKHigh_8 : (LtabHigh2.drop 145).take 6 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 145).take 6) := by
  decide +kernel

/-- `B_k` 151…155: 118064 entry-steps. -/
theorem tabOKHigh_9 : (LtabHigh2.drop 151).take 5 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 151).take 5) := by
  decide +kernel

