import JSP773.Cert.TriC0TabHigh2
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 15…19 of the hoisted expansion table of `triple-high` (task T15).
Work in this module: 527186 entry-steps. -/
/-- `B_k` 181…183: 91302 entry-steps. -/
theorem tabOKHigh_15 : (LtabHigh2.drop 181).take 3 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 181).take 3) := by
  decide +kernel

/-- `B_k` 184…188: 115046 entry-steps. -/
theorem tabOKHigh_16 : (LtabHigh2.drop 184).take 5 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 184).take 5) := by
  decide +kernel

/-- `B_k` 189…192: 115085 entry-steps. -/
theorem tabOKHigh_17 : (LtabHigh2.drop 189).take 4 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 189).take 4) := by
  decide +kernel

/-- `B_k` 193…195: 92365 entry-steps. -/
theorem tabOKHigh_18 : (LtabHigh2.drop 193).take 3 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 193).take 3) := by
  decide +kernel

/-- `B_k` 196…198: 113388 entry-steps. -/
theorem tabOKHigh_19 : (LtabHigh2.drop 196).take 3 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 196).take 3) := by
  decide +kernel

