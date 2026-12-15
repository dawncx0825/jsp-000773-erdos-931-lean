import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 54…59 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 587339 entry-steps. -/
/-- `B_k` 282…283: 82921 entry-steps. -/
theorem tabOKLow_54 : (LtabLow.drop 282).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 282).take 2) := by
  decide +kernel

/-- `B_k` 284…286: 118922 entry-steps. -/
theorem tabOKLow_55 : (LtabLow.drop 284).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 284).take 3) := by
  decide +kernel

/-- `B_k` 287…288: 83812 entry-steps. -/
theorem tabOKLow_56 : (LtabLow.drop 287).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 287).take 2) := by
  decide +kernel

/-- `B_k` 289…290: 101282 entry-steps. -/
theorem tabOKLow_57 : (LtabLow.drop 289).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 289).take 2) := by
  decide +kernel

/-- `B_k` 291…292: 96839 entry-steps. -/
theorem tabOKLow_58 : (LtabLow.drop 291).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 291).take 2) := by
  decide +kernel

/-- `B_k` 293…295: 103563 entry-steps. -/
theorem tabOKLow_59 : (LtabLow.drop 293).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 293).take 3) := by
  decide +kernel

