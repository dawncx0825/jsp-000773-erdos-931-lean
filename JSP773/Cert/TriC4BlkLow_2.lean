import JSP773.TriLowSplit
import JSP773.Cert.TriSlice2_0
import JSP773.Cert.TriSlice2_1
import JSP773.Cert.TriSlice2_2
import JSP773.Cert.TriSlice2_3
import JSP773.Cert.TriSlice2_4
import JSP773.Cert.TriSlice2_5

open JSP773.TriC0 JSP773.TriC1 JSP773.TriC4
/-- All label codes for block 51 are covered by six contiguous ranges. -/
theorem clearLow_3 (hw : certWF certLow = true)
    (ht : LtabLow = expandAll true certLow.shF certLow.shG 11 certLow.jets) :
    ClearedList certLow (((blockList certLow).drop 51).take 1) := by
  refine cleared_slice (b := (false,false,4,4)) (by decide +kernel) (finish_range hw ?_)
  have h0 := clearRange_of_check hw ht false false 4 4 (by decide) lowGroup0_eq lowCheck2_0
  have h1 := clearRange_of_check hw ht false false 4 4 (by decide) lowGroup1_eq lowCheck2_1
  have h2 := clearRange_of_check hw ht false false 4 4 (by decide) lowGroup2_eq lowCheck2_2
  have h3 := clearRange_of_check hw ht false false 4 4 (by decide) lowGroup3_eq lowCheck2_3
  have h4 := clearRange_of_check hw ht false false 4 4 (by decide) lowGroup4_eq lowCheck2_4
  have h5 := clearRange_of_check hw ht false false 4 4 (by decide) lowGroup5_eq lowCheck2_5
  exact (combine_range (combine_range (combine_range (combine_range (combine_range h0 h1) h2) h3) h4) h5)

#print axioms clearLow_3
