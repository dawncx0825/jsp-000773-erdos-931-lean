import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 42…48 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 587757 entry-steps. -/
/-- `B_k` 260…260: 64141 entry-steps. -/
theorem tabOKLow_42 : (LtabLow.drop 260).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 260).take 1) := by
  decide +kernel

/-- `B_k` 261…262: 106394 entry-steps. -/
theorem tabOKLow_43 : (LtabLow.drop 261).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 261).take 2) := by
  decide +kernel

/-- `B_k` 263…263: 56214 entry-steps. -/
theorem tabOKLow_44 : (LtabLow.drop 263).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 263).take 1) := by
  decide +kernel

/-- `B_k` 264…265: 113464 entry-steps. -/
theorem tabOKLow_45 : (LtabLow.drop 264).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 264).take 2) := by
  decide +kernel

/-- `B_k` 266…266: 67408 entry-steps. -/
theorem tabOKLow_46 : (LtabLow.drop 266).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 266).take 1) := by
  decide +kernel

/-- `B_k` 267…267: 63250 entry-steps. -/
theorem tabOKLow_47 : (LtabLow.drop 267).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 267).take 1) := by
  decide +kernel

/-- `B_k` 268…269: 116886 entry-steps. -/
theorem tabOKLow_48 : (LtabLow.drop 268).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 268).take 2) := by
  decide +kernel

