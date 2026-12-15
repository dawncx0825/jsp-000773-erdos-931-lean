import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 0…4 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 572780 entry-steps. -/
/-- `B_k` 0…52: 116533 entry-steps. -/
theorem tabOKLow_0 : LtabLow.take 53 =
    expandAll true certLow.shF certLow.shG 11 (certLow.jets.take 53) := by
  decide +kernel

/-- `B_k` 53…73: 113608 entry-steps. -/
theorem tabOKLow_1 : (LtabLow.drop 53).take 21 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 53).take 21) := by
  decide +kernel

/-- `B_k` 74…87: 118108 entry-steps. -/
theorem tabOKLow_2 : (LtabLow.drop 74).take 14 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 74).take 14) := by
  decide +kernel

/-- `B_k` 88…96: 109615 entry-steps. -/
theorem tabOKLow_3 : (LtabLow.drop 88).take 9 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 88).take 9) := by
  decide +kernel

/-- `B_k` 97…109: 114916 entry-steps. -/
theorem tabOKLow_4 : (LtabLow.drop 97).take 13 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 97).take 13) := by
  decide +kernel

