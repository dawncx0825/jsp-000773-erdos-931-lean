import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 20…24 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 491885 entry-steps. -/
/-- `B_k` 198…200: 100518 entry-steps. -/
theorem tabOKLow_20 : (LtabLow.drop 198).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 198).take 3) := by
  decide +kernel

/-- `B_k` 201…204: 111626 entry-steps. -/
theorem tabOKLow_21 : (LtabLow.drop 201).take 4 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 201).take 4) := by
  decide +kernel

/-- `B_k` 205…206: 84706 entry-steps. -/
theorem tabOKLow_22 : (LtabLow.drop 205).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 205).take 2) := by
  decide +kernel

/-- `B_k` 207…209: 97135 entry-steps. -/
theorem tabOKLow_23 : (LtabLow.drop 207).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 207).take 3) := by
  decide +kernel

/-- `B_k` 210…212: 97900 entry-steps. -/
theorem tabOKLow_24 : (LtabLow.drop 210).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 210).take 3) := by
  decide +kernel

