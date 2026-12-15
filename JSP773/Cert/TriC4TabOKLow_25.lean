import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 145…147 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 278691 entry-steps. -/
/-- `B_k` 385…385: 97287 entry-steps. -/
theorem tabOKLow_145 : (LtabLow.drop 385).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 385).take 1) := by
  decide +kernel

/-- `B_k` 386…386: 87489 entry-steps. -/
theorem tabOKLow_146 : (LtabLow.drop 386).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 386).take 1) := by
  decide +kernel

/-- `B_k` 387…387: 93915 entry-steps. -/
theorem tabOKLow_147 : (LtabLow.drop 387).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 387).take 1) := by
  decide +kernel

