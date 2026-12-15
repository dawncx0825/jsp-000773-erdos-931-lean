import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 101…106 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 544731 entry-steps. -/
/-- `B_k` 341…341: 95356 entry-steps. -/
theorem tabOKLow_101 : (LtabLow.drop 341).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 341).take 1) := by
  decide +kernel

/-- `B_k` 342…342: 83626 entry-steps. -/
theorem tabOKLow_102 : (LtabLow.drop 342).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 342).take 1) := by
  decide +kernel

/-- `B_k` 343…343: 88955 entry-steps. -/
theorem tabOKLow_103 : (LtabLow.drop 343).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 343).take 1) := by
  decide +kernel

/-- `B_k` 344…344: 93136 entry-steps. -/
theorem tabOKLow_104 : (LtabLow.drop 344).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 344).take 1) := by
  decide +kernel

/-- `B_k` 345…345: 96560 entry-steps. -/
theorem tabOKLow_105 : (LtabLow.drop 345).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 345).take 1) := by
  decide +kernel

/-- `B_k` 346…346: 87098 entry-steps. -/
theorem tabOKLow_106 : (LtabLow.drop 346).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 346).take 1) := by
  decide +kernel

