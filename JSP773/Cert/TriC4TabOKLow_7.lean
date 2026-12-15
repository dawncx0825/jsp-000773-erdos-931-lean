import JSP773.Cert.TriC4TabLow
set_option maxRecDepth 8000000
open JSP773.TriC0

/-! Slices 35…41 of the hoisted expansion table of `triple-low` (task T15).
Work in this module: 557614 entry-steps. -/
/-- `B_k` 248…250: 116802 entry-steps. -/
theorem tabOKLow_35 : (LtabLow.drop 248).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 248).take 3) := by
  decide +kernel

/-- `B_k` 251…253: 63882 entry-steps. -/
theorem tabOKLow_36 : (LtabLow.drop 251).take 3 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 251).take 3) := by
  decide +kernel

/-- `B_k` 254…255: 116743 entry-steps. -/
theorem tabOKLow_37 : (LtabLow.drop 254).take 2 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 254).take 2) := by
  decide +kernel

/-- `B_k` 256…256: 68069 entry-steps. -/
theorem tabOKLow_38 : (LtabLow.drop 256).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 256).take 1) := by
  decide +kernel

/-- `B_k` 257…257: 66442 entry-steps. -/
theorem tabOKLow_39 : (LtabLow.drop 257).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 257).take 1) := by
  decide +kernel

/-- `B_k` 258…258: 58189 entry-steps. -/
theorem tabOKLow_40 : (LtabLow.drop 258).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 258).take 1) := by
  decide +kernel

/-- `B_k` 259…259: 67487 entry-steps. -/
theorem tabOKLow_41 : (LtabLow.drop 259).take 1 =
    expandAll true certLow.shF certLow.shG 11 ((certLow.jets.drop 259).take 1) := by
  decide +kernel

