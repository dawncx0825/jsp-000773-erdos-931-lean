import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 112…116 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 542435 entry-steps. -/
/-- `B_k` 352…352: 112512 entry-steps. -/
theorem tabOKLow_112 : (LtabLow.drop 352).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 352).take 1) := by
  decide +kernel

/-- `B_k` 353…353: 111539 entry-steps. -/
theorem tabOKLow_113 : (LtabLow.drop 353).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 353).take 1) := by
  decide +kernel

/-- `B_k` 354…354: 103991 entry-steps. -/
theorem tabOKLow_114 : (LtabLow.drop 354).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 354).take 1) := by
  decide +kernel

/-- `B_k` 355…355: 104667 entry-steps. -/
theorem tabOKLow_115 : (LtabLow.drop 355).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 355).take 1) := by
  decide +kernel

/-- `B_k` 356…356: 109726 entry-steps. -/
theorem tabOKLow_116 : (LtabLow.drop 356).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 356).take 1) := by
  decide +kernel

