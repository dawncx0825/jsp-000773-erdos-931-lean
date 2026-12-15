import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 80…85 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 524966 entry-steps. -/
/-- `B_k` 317…317: 92614 entry-steps. -/
theorem tabOKLow_80 : (LtabLow.drop 317).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 317).take 1) := by
  decide +kernel

/-- `B_k` 318…318: 83934 entry-steps. -/
theorem tabOKLow_81 : (LtabLow.drop 318).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 318).take 1) := by
  decide +kernel

/-- `B_k` 319…319: 94540 entry-steps. -/
theorem tabOKLow_82 : (LtabLow.drop 319).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 319).take 1) := by
  decide +kernel

/-- `B_k` 320…320: 94174 entry-steps. -/
theorem tabOKLow_83 : (LtabLow.drop 320).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 320).take 1) := by
  decide +kernel

/-- `B_k` 321…321: 91741 entry-steps. -/
theorem tabOKLow_84 : (LtabLow.drop 321).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 321).take 1) := by
  decide +kernel

/-- `B_k` 322…322: 67963 entry-steps. -/
theorem tabOKLow_85 : (LtabLow.drop 322).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 322).take 1) := by
  decide +kernel

