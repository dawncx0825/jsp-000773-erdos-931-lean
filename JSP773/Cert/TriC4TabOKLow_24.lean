import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 140…144 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 560594 entry-steps. -/
/-- `B_k` 380…380: 113961 entry-steps. -/
theorem tabOKLow_140 : (LtabLow.drop 380).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 380).take 1) := by
  decide +kernel

/-- `B_k` 381…381: 119140 entry-steps. -/
theorem tabOKLow_141 : (LtabLow.drop 381).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 381).take 1) := by
  decide +kernel

/-- `B_k` 382…382: 113744 entry-steps. -/
theorem tabOKLow_142 : (LtabLow.drop 382).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 382).take 1) := by
  decide +kernel

/-- `B_k` 383…383: 119543 entry-steps. -/
theorem tabOKLow_143 : (LtabLow.drop 383).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 383).take 1) := by
  decide +kernel

/-- `B_k` 384…384: 94206 entry-steps. -/
theorem tabOKLow_144 : (LtabLow.drop 384).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 384).take 1) := by
  decide +kernel

