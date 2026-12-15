import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 93…100 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 587401 entry-steps. -/
/-- `B_k` 333…333: 65262 entry-steps. -/
theorem tabOKLow_93 : (LtabLow.drop 333).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 333).take 1) := by
  decide +kernel

/-- `B_k` 334…334: 76954 entry-steps. -/
theorem tabOKLow_94 : (LtabLow.drop 334).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 334).take 1) := by
  decide +kernel

/-- `B_k` 335…335: 69175 entry-steps. -/
theorem tabOKLow_95 : (LtabLow.drop 335).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 335).take 1) := by
  decide +kernel

/-- `B_k` 336…336: 69457 entry-steps. -/
theorem tabOKLow_96 : (LtabLow.drop 336).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 336).take 1) := by
  decide +kernel

/-- `B_k` 337…337: 73256 entry-steps. -/
theorem tabOKLow_97 : (LtabLow.drop 337).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 337).take 1) := by
  decide +kernel

/-- `B_k` 338…338: 60499 entry-steps. -/
theorem tabOKLow_98 : (LtabLow.drop 338).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 338).take 1) := by
  decide +kernel

/-- `B_k` 339…339: 78381 entry-steps. -/
theorem tabOKLow_99 : (LtabLow.drop 339).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 339).take 1) := by
  decide +kernel

/-- `B_k` 340…340: 94417 entry-steps. -/
theorem tabOKLow_100 : (LtabLow.drop 340).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 340).take 1) := by
  decide +kernel

