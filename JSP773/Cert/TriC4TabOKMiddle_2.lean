import JSP773.Cert.TriC4TabMiddle
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 10…14 of the hoisted expansion table of `triple-middle` (task T15).
Work in this module: 532030 entry-steps. -/
/-- `B_k` 150…154: 95675 entry-steps. -/
theorem tabOKMiddle_10 : (LtabMiddle.drop 150).take 5 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 150).take 5) := by
  decide +kernel

/-- `B_k` 155…159: 106111 entry-steps. -/
theorem tabOKMiddle_11 : (LtabMiddle.drop 155).take 5 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 155).take 5) := by
  decide +kernel

/-- `B_k` 160…164: 108311 entry-steps. -/
theorem tabOKMiddle_12 : (LtabMiddle.drop 160).take 5 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 160).take 5) := by
  decide +kernel

/-- `B_k` 165…167: 102725 entry-steps. -/
theorem tabOKMiddle_13 : (LtabMiddle.drop 165).take 3 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 165).take 3) := by
  decide +kernel

/-- `B_k` 168…171: 119208 entry-steps. -/
theorem tabOKMiddle_14 : (LtabMiddle.drop 168).take 4 =
    expandAll true certMiddle.shF certMiddle.shG 11 ((certMiddle.jets.drop 168).take 4) := by
  decide +kernel

