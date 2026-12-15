import JSP773.Cert.TriC0TabHigh2
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 0…4 of the hoisted expansion table of `triple-high` (task T15).
Work in this module: 573131 entry-steps. -/
/-- `B_k` 0…55: 116947 entry-steps. -/
theorem tabOKHigh_0 : LtabHigh2.take 56 =
    expandAll true certHigh.shF certHigh.shG 10 (certHigh.jets.take 56) := by
  decide +kernel

/-- `B_k` 56…78: 119651 entry-steps. -/
theorem tabOKHigh_1 : (LtabHigh2.drop 56).take 23 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 56).take 23) := by
  decide +kernel

/-- `B_k` 79…95: 116912 entry-steps. -/
theorem tabOKHigh_2 : (LtabHigh2.drop 79).take 17 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 79).take 17) := by
  decide +kernel

/-- `B_k` 96…108: 110543 entry-steps. -/
theorem tabOKHigh_3 : (LtabHigh2.drop 96).take 13 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 96).take 13) := by
  decide +kernel

/-- `B_k` 109…117: 109078 entry-steps. -/
theorem tabOKHigh_4 : (LtabHigh2.drop 109).take 9 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 109).take 9) := by
  decide +kernel

