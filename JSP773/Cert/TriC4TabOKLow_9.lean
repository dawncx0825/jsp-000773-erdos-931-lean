import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 49…53 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 525807 entry-steps. -/
/-- `B_k` 270…271: 107578 entry-steps. -/
theorem tabOKLow_49 : (LtabLow.drop 270).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 270).take 2) := by
  decide +kernel

/-- `B_k` 272…273: 117171 entry-steps. -/
theorem tabOKLow_50 : (LtabLow.drop 272).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 272).take 2) := by
  decide +kernel

/-- `B_k` 274…276: 111840 entry-steps. -/
theorem tabOKLow_51 : (LtabLow.drop 274).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 274).take 3) := by
  decide +kernel

/-- `B_k` 277…279: 107769 entry-steps. -/
theorem tabOKLow_52 : (LtabLow.drop 277).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 277).take 3) := by
  decide +kernel

/-- `B_k` 280…281: 81449 entry-steps. -/
theorem tabOKLow_53 : (LtabLow.drop 280).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 280).take 2) := by
  decide +kernel

