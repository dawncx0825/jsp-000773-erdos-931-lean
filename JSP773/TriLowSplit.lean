import JSP773.TriFilter
import JSP773.Cert.TriC0LowData

namespace JSP773.TriC4
open JSP773.TriC0 JSP773.TriC1

/-- The assertion on the half-open interval of packed label codes. -/
def ClearRange (b : MarkBlock) (lo hi : Nat) : Prop :=
  ∀ (p q : Nat) (D₁ D₂ : List Nat),
    1 ≤ b.2.2.1 → 1 ≤ b.2.2.2 → 1 ≤ p → 1 ≤ q →
    lo ≤ codeOf certLow D₁ D₂ → codeOf certLow D₁ D₂ < hi →
    p * b.2.2.1 + q * b.2.2.2 + D₁.sum + D₂.sum < certLow.w →
    specCoef certLow b.1 b.2.1 b.2.2.1 b.2.2.2 p q D₁ D₂ = 0

theorem combine_range {b : MarkBlock} {i j k : Nat}
    (x : ClearRange b i j) (y : ClearRange b j k) : ClearRange b i k := by
  intro p q D E hX hY hp hq hmin hmax h
  rcases lt_or_ge (codeOf certLow D E) j with hlt | hge
  · exact x p q D E hX hY hp hq hmin hlt h
  · exact y p q D E hX hY hp hq hge hmax h

private theorem boundF (i : Nat) (hl : 1 ≤ i) (hh : i ≤ certLow.o) :
    certLow.shF.getD (i-1) 0 ≤ 512000000000 := by
  change i ≤ 5 at hh
  interval_cases i <;> decide +kernel

private theorem boundG (i : Nat) (hl : 1 ≤ i) (hh : i ≤ certLow.o) :
    certLow.shG.getD (i-1) 0 ≤ 512000000000 := by
  change i ≤ 5 at hh
  interval_cases i <;> decide +kernel

theorem finish_range {b : MarkBlock} (hw : certWF certLow = true)
    (h : ClearRange b 0 100000000000000) : Cleared certLow b := by
  intro p q D E hX hY hp hq ht
  by_cases inside : LabOK certLow D ∧ LabOK certLow E
  · apply h p q D E hX hY hp hq (Nat.zero_le _) _ ht
    have hd := ecode_bound _ boundF D inside.1
    have he := ecode_bound _ boundG E inside.2
    rw [codeOf]
    change _ < 19 at ht
    omega
  · exact specCoef_eq_zero_of_lab (wf_of_certWF hw) _ _ _ _ _ _ inside

theorem clearRange_of_check {t small : List (List Ent)} {lo hi : Nat}
    (hw : certWF certLow = true) (ht : t = expandAll true certLow.shF certLow.shG 11 certLow.jets)
    (u v : Bool) (X Y : Nat) (hc : certLow.w - X - Y - 1 ≤ 11)
    (hg : t.map (filterGrp lo hi) = small)
    (ok : blockOKT certLow small u v X Y = true) : ClearRange (u,v,X,Y) lo hi := by
  intro p q D E hX hY hp hq hmin hmax h
  exact blockFilter_sound certLow true t 11 u v X Y p q lo hi D E hw ht (by decide)
    hc hX hY hp hq (by simp) small hg ok hmin hmax h

#print axioms finish_range
#print axioms clearRange_of_check
end JSP773.TriC4
