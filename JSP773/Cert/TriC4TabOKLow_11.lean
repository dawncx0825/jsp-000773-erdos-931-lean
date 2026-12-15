import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 60…66 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 587002 entry-steps. -/
/-- `B_k` 296…297: 107875 entry-steps. -/
theorem tabOKLow_60 : (LtabLow.drop 296).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 296).take 2) := by
  decide +kernel

/-- `B_k` 298…298: 81784 entry-steps. -/
theorem tabOKLow_61 : (LtabLow.drop 298).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 298).take 1) := by
  decide +kernel

/-- `B_k` 299…299: 77224 entry-steps. -/
theorem tabOKLow_62 : (LtabLow.drop 299).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 299).take 1) := by
  decide +kernel

/-- `B_k` 300…300: 77848 entry-steps. -/
theorem tabOKLow_63 : (LtabLow.drop 300).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 300).take 1) := by
  decide +kernel

/-- `B_k` 301…301: 86071 entry-steps. -/
theorem tabOKLow_64 : (LtabLow.drop 301).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 301).take 1) := by
  decide +kernel

/-- `B_k` 302…302: 78867 entry-steps. -/
theorem tabOKLow_65 : (LtabLow.drop 302).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 302).take 1) := by
  decide +kernel

/-- `B_k` 303…303: 77333 entry-steps. -/
theorem tabOKLow_66 : (LtabLow.drop 303).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 303).take 1) := by
  decide +kernel

