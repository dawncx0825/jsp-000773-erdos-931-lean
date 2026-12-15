import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 30…34 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 502720 entry-steps. -/
/-- `B_k` 233…236: 115858 entry-steps. -/
theorem tabOKLow_30 : (LtabLow.drop 233).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 233).take 4) := by
  decide +kernel

/-- `B_k` 237…238: 81608 entry-steps. -/
theorem tabOKLow_31 : (LtabLow.drop 237).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 237).take 2) := by
  decide +kernel

/-- `B_k` 239…241: 106237 entry-steps. -/
theorem tabOKLow_32 : (LtabLow.drop 239).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 239).take 3) := by
  decide +kernel

/-- `B_k` 242…245: 110431 entry-steps. -/
theorem tabOKLow_33 : (LtabLow.drop 242).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 242).take 4) := by
  decide +kernel

/-- `B_k` 246…247: 88586 entry-steps. -/
theorem tabOKLow_34 : (LtabLow.drop 246).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 246).take 2) := by
  decide +kernel

