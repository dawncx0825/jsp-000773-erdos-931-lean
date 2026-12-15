import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 128…134 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 559871 entry-steps. -/
/-- `B_k` 368…368: 54944 entry-steps. -/
theorem tabOKLow_128 : (LtabLow.drop 368).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 368).take 1) := by
  decide +kernel

/-- `B_k` 369…369: 69215 entry-steps. -/
theorem tabOKLow_129 : (LtabLow.drop 369).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 369).take 1) := by
  decide +kernel

/-- `B_k` 370…370: 63079 entry-steps. -/
theorem tabOKLow_130 : (LtabLow.drop 370).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 370).take 1) := by
  decide +kernel

/-- `B_k` 371…371: 95167 entry-steps. -/
theorem tabOKLow_131 : (LtabLow.drop 371).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 371).take 1) := by
  decide +kernel

/-- `B_k` 372…372: 83603 entry-steps. -/
theorem tabOKLow_132 : (LtabLow.drop 372).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 372).take 1) := by
  decide +kernel

/-- `B_k` 373…373: 96509 entry-steps. -/
theorem tabOKLow_133 : (LtabLow.drop 373).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 373).take 1) := by
  decide +kernel

/-- `B_k` 374…374: 97354 entry-steps. -/
theorem tabOKLow_134 : (LtabLow.drop 374).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 374).take 1) := by
  decide +kernel

