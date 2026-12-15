import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 107…111 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 494982 entry-steps. -/
/-- `B_k` 347…347: 92281 entry-steps. -/
theorem tabOKLow_107 : (LtabLow.drop 347).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 347).take 1) := by
  decide +kernel

/-- `B_k` 348…348: 98904 entry-steps. -/
theorem tabOKLow_108 : (LtabLow.drop 348).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 348).take 1) := by
  decide +kernel

/-- `B_k` 349…349: 92898 entry-steps. -/
theorem tabOKLow_109 : (LtabLow.drop 349).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 349).take 1) := by
  decide +kernel

/-- `B_k` 350…350: 105743 entry-steps. -/
theorem tabOKLow_110 : (LtabLow.drop 350).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 350).take 1) := by
  decide +kernel

/-- `B_k` 351…351: 105156 entry-steps. -/
theorem tabOKLow_111 : (LtabLow.drop 351).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 351).take 1) := by
  decide +kernel

