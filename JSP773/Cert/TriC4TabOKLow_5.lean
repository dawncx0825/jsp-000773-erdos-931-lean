import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 25…29 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 539863 entry-steps. -/
/-- `B_k` 213…217: 117383 entry-steps. -/
theorem tabOKLow_25 : (LtabLow.drop 213).take 5 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 213).take 5) := by
  decide +kernel

/-- `B_k` 218…221: 95887 entry-steps. -/
theorem tabOKLow_26 : (LtabLow.drop 218).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 218).take 4) := by
  decide +kernel

/-- `B_k` 222…225: 108821 entry-steps. -/
theorem tabOKLow_27 : (LtabLow.drop 222).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 222).take 4) := by
  decide +kernel

/-- `B_k` 226…229: 118423 entry-steps. -/
theorem tabOKLow_28 : (LtabLow.drop 226).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 226).take 4) := by
  decide +kernel

/-- `B_k` 230…232: 99349 entry-steps. -/
theorem tabOKLow_29 : (LtabLow.drop 230).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 230).take 3) := by
  decide +kernel

