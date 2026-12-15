import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 135…139 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 569799 entry-steps. -/
/-- `B_k` 375…375: 108108 entry-steps. -/
theorem tabOKLow_135 : (LtabLow.drop 375).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 375).take 1) := by
  decide +kernel

/-- `B_k` 376…376: 117803 entry-steps. -/
theorem tabOKLow_136 : (LtabLow.drop 376).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 376).take 1) := by
  decide +kernel

/-- `B_k` 377…377: 108827 entry-steps. -/
theorem tabOKLow_137 : (LtabLow.drop 377).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 377).take 1) := by
  decide +kernel

/-- `B_k` 378…378: 117421 entry-steps. -/
theorem tabOKLow_138 : (LtabLow.drop 378).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 378).take 1) := by
  decide +kernel

/-- `B_k` 379…379: 117640 entry-steps. -/
theorem tabOKLow_139 : (LtabLow.drop 379).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 379).take 1) := by
  decide +kernel

