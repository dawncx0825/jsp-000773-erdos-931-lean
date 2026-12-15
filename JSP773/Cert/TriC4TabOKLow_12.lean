import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 67…73 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 581529 entry-steps. -/
/-- `B_k` 304…304: 80183 entry-steps. -/
theorem tabOKLow_67 : (LtabLow.drop 304).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 304).take 1) := by
  decide +kernel

/-- `B_k` 305…305: 75100 entry-steps. -/
theorem tabOKLow_68 : (LtabLow.drop 305).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 305).take 1) := by
  decide +kernel

/-- `B_k` 306…306: 83800 entry-steps. -/
theorem tabOKLow_69 : (LtabLow.drop 306).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 306).take 1) := by
  decide +kernel

/-- `B_k` 307…307: 78705 entry-steps. -/
theorem tabOKLow_70 : (LtabLow.drop 307).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 307).take 1) := by
  decide +kernel

/-- `B_k` 308…308: 77308 entry-steps. -/
theorem tabOKLow_71 : (LtabLow.drop 308).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 308).take 1) := by
  decide +kernel

/-- `B_k` 309…309: 92511 entry-steps. -/
theorem tabOKLow_72 : (LtabLow.drop 309).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 309).take 1) := by
  decide +kernel

/-- `B_k` 310…310: 93922 entry-steps. -/
theorem tabOKLow_73 : (LtabLow.drop 310).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 310).take 1) := by
  decide +kernel

