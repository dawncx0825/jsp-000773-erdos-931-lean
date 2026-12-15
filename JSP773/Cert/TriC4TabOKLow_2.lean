import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 10…14 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 552078 entry-steps. -/
/-- `B_k` 147…153: 117176 entry-steps. -/
theorem tabOKLow_10 : (LtabLow.drop 147).take 7 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 147).take 7) := by
  decide +kernel

/-- `B_k` 154…159: 115517 entry-steps. -/
theorem tabOKLow_11 : (LtabLow.drop 154).take 6 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 154).take 6) := by
  decide +kernel

/-- `B_k` 160…167: 114088 entry-steps. -/
theorem tabOKLow_12 : (LtabLow.drop 160).take 8 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 160).take 8) := by
  decide +kernel

/-- `B_k` 168…173: 114886 entry-steps. -/
theorem tabOKLow_13 : (LtabLow.drop 168).take 6 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 168).take 6) := by
  decide +kernel

/-- `B_k` 174…178: 90411 entry-steps. -/
theorem tabOKLow_14 : (LtabLow.drop 174).take 5 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 174).take 5) := by
  decide +kernel

