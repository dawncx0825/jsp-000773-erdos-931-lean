import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 117…121 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 539524 entry-steps. -/
/-- `B_k` 357…357: 102118 entry-steps. -/
theorem tabOKLow_117 : (LtabLow.drop 357).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 357).take 1) := by
  decide +kernel

/-- `B_k` 358…358: 110732 entry-steps. -/
theorem tabOKLow_118 : (LtabLow.drop 358).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 358).take 1) := by
  decide +kernel

/-- `B_k` 359…359: 113627 entry-steps. -/
theorem tabOKLow_119 : (LtabLow.drop 359).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 359).take 1) := by
  decide +kernel

/-- `B_k` 360…360: 101641 entry-steps. -/
theorem tabOKLow_120 : (LtabLow.drop 360).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 360).take 1) := by
  decide +kernel

/-- `B_k` 361…361: 111406 entry-steps. -/
theorem tabOKLow_121 : (LtabLow.drop 361).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 361).take 1) := by
  decide +kernel

