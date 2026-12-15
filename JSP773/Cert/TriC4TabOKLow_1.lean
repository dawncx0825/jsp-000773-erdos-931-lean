import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 5…9 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 552920 entry-steps. -/
/-- `B_k` 110…120: 111547 entry-steps. -/
theorem tabOKLow_5 : (LtabLow.drop 110).take 11 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 110).take 11) := by
  decide +kernel

/-- `B_k` 121…128: 103084 entry-steps. -/
theorem tabOKLow_6 : (LtabLow.drop 121).take 8 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 121).take 8) := by
  decide +kernel

/-- `B_k` 129…134: 104153 entry-steps. -/
theorem tabOKLow_7 : (LtabLow.drop 129).take 6 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 129).take 6) := by
  decide +kernel

/-- `B_k` 135…140: 118194 entry-steps. -/
theorem tabOKLow_8 : (LtabLow.drop 135).take 6 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 135).take 6) := by
  decide +kernel

/-- `B_k` 141…146: 115942 entry-steps. -/
theorem tabOKLow_9 : (LtabLow.drop 141).take 6 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 141).take 6) := by
  decide +kernel

