import JSP773.DUnSealPairs
import JSP773.Cert.R1623

namespace JSP773.DUnSeal
open JSP773.DChain

theorem rankExcl1623 : RankExcl ℂ Recs.r1623 :=
  rankExcl_of_closed (R := Recs.r1623) (𝕜 := ℂ) @rec1623

theorem onePole196_of_two_records (first : RankExcl ℂ Recs.r1621)
    (second : RankExcl ℂ Recs.r1622) : IsEmpty (OnePoleData 196 3) :=
  isEmpty_onePoleData_196_3 first second rankExcl1623

end JSP773.DUnSeal
