import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 86…92 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 580837 entry-steps. -/
/-- `B_k` 323…323: 76174 entry-steps. -/
theorem tabOKLow_86 : (LtabLow.drop 323).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 323).take 1) := by
  decide +kernel

/-- `B_k` 324…324: 80245 entry-steps. -/
theorem tabOKLow_87 : (LtabLow.drop 324).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 324).take 1) := by
  decide +kernel

/-- `B_k` 325…325: 80807 entry-steps. -/
theorem tabOKLow_88 : (LtabLow.drop 325).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 325).take 1) := by
  decide +kernel

/-- `B_k` 326…327: 87942 entry-steps. -/
theorem tabOKLow_89 : (LtabLow.drop 326).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 326).take 2) := by
  decide +kernel

/-- `B_k` 328…329: 97541 entry-steps. -/
theorem tabOKLow_90 : (LtabLow.drop 328).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 328).take 2) := by
  decide +kernel

/-- `B_k` 330…331: 87710 entry-steps. -/
theorem tabOKLow_91 : (LtabLow.drop 330).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 330).take 2) := by
  decide +kernel

/-- `B_k` 332…332: 70418 entry-steps. -/
theorem tabOKLow_92 : (LtabLow.drop 332).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 332).take 1) := by
  decide +kernel

