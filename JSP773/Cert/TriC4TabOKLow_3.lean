import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 15…19 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 511736 entry-steps. -/
/-- `B_k` 179…182: 114294 entry-steps. -/
theorem tabOKLow_15 : (LtabLow.drop 179).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 179).take 4) := by
  decide +kernel

/-- `B_k` 183…186: 98149 entry-steps. -/
theorem tabOKLow_16 : (LtabLow.drop 183).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 183).take 4) := by
  decide +kernel

/-- `B_k` 187…190: 89266 entry-steps. -/
theorem tabOKLow_17 : (LtabLow.drop 187).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 187).take 4) := by
  decide +kernel

/-- `B_k` 191…193: 108529 entry-steps. -/
theorem tabOKLow_18 : (LtabLow.drop 191).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 191).take 3) := by
  decide +kernel

/-- `B_k` 194…197: 101498 entry-steps. -/
theorem tabOKLow_19 : (LtabLow.drop 194).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 194).take 4) := by
  decide +kernel

