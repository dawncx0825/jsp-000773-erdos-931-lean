import JSP773.Cert.TriC0TabHigh2
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 10…14 of the hoisted expansion table of `triple-high` (task T15).
Work in this module: 523893 entry-steps. -/
/-- `B_k` 156…162: 113350 entry-steps. -/
theorem tabOKHigh_10 : (LtabHigh2.drop 156).take 7 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 156).take 7) := by
  decide +kernel

/-- `B_k` 163…168: 105039 entry-steps. -/
theorem tabOKHigh_11 : (LtabHigh2.drop 163).take 6 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 163).take 6) := by
  decide +kernel

/-- `B_k` 169…173: 102183 entry-steps. -/
theorem tabOKHigh_12 : (LtabHigh2.drop 169).take 5 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 169).take 5) := by
  decide +kernel

/-- `B_k` 174…177: 110200 entry-steps. -/
theorem tabOKHigh_13 : (LtabHigh2.drop 174).take 4 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 174).take 4) := by
  decide +kernel

/-- `B_k` 178…180: 93121 entry-steps. -/
theorem tabOKHigh_14 : (LtabHigh2.drop 178).take 3 =
    expandAll true certHigh.shF certHigh.shG 10 ((certHigh.jets.drop 178).take 3) := by
  decide +kernel

