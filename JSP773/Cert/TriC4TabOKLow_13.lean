import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 74…79 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 517902 entry-steps. -/
/-- `B_k` 311…311: 85567 entry-steps. -/
theorem tabOKLow_74 : (LtabLow.drop 311).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 311).take 1) := by
  decide +kernel

/-- `B_k` 312…312: 94950 entry-steps. -/
theorem tabOKLow_75 : (LtabLow.drop 312).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 312).take 1) := by
  decide +kernel

/-- `B_k` 313…313: 92364 entry-steps. -/
theorem tabOKLow_76 : (LtabLow.drop 313).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 313).take 1) := by
  decide +kernel

/-- `B_k` 314…314: 87513 entry-steps. -/
theorem tabOKLow_77 : (LtabLow.drop 314).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 314).take 1) := by
  decide +kernel

/-- `B_k` 315…315: 74068 entry-steps. -/
theorem tabOKLow_78 : (LtabLow.drop 315).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 315).take 1) := by
  decide +kernel

/-- `B_k` 316…316: 83440 entry-steps. -/
theorem tabOKLow_79 : (LtabLow.drop 316).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 316).take 1) := by
  decide +kernel

