import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 122…127 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 595766 entry-steps. -/
/-- `B_k` 362…362: 112389 entry-steps. -/
theorem tabOKLow_122 : (LtabLow.drop 362).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 362).take 1) := by
  decide +kernel

/-- `B_k` 363…363: 114072 entry-steps. -/
theorem tabOKLow_123 : (LtabLow.drop 363).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 363).take 1) := by
  decide +kernel

/-- `B_k` 364…364: 87514 entry-steps. -/
theorem tabOKLow_124 : (LtabLow.drop 364).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 364).take 1) := by
  decide +kernel

/-- `B_k` 365…365: 92531 entry-steps. -/
theorem tabOKLow_125 : (LtabLow.drop 365).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 365).take 1) := by
  decide +kernel

/-- `B_k` 366…366: 94313 entry-steps. -/
theorem tabOKLow_126 : (LtabLow.drop 366).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 366).take 1) := by
  decide +kernel

/-- `B_k` 367…367: 94947 entry-steps. -/
theorem tabOKLow_127 : (LtabLow.drop 367).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 367).take 1) := by
  decide +kernel

