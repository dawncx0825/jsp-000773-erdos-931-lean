import JSP773.DCount

/-!
# Appendix D §4.2: the generic test

In a parity class with more columns than equations, counting gives a nonzero relation satisfying
condition (3).  If in addition no two columns of the class have the same slack, the least-slack
column of that relation is unique, which §1 forbids.  This is Peilin's `generic` test.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Generic test.** More columns than equations, all slacks positive and no two equal, is
impossible. -/
theorem generic_no_relation {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {Cols : Finset (ℕ × ℕ × ℕ)} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hpos : ∀ p ∈ Cols, 0 < slackT K L f.natDegree g.natDegree w x y p)
    (hinj : ∀ p ∈ Cols, ∀ q ∈ Cols, p ≠ q →
      slackT K L f.natDegree g.natDegree w x y p ≠ slackT K L f.natDegree g.natDegree w x y q)
    (hcard : (rowSet K L u v w x y).card < Cols.card) : False := by
  classical
  obtain ⟨c, ⟨p₁, hp₁, hc₁⟩, hzero, hrows⟩ := exists_relation (𝕜 := 𝕜) hcard
  set S := Cols.filter fun p => c p ≠ 0 with hS
  have hSne : S.Nonempty := ⟨p₁, by simp only [hS, mem_filter]; exact ⟨hp₁, hc₁⟩⟩
  obtain ⟨p₀, hp₀S, hmin⟩ :=
    S.exists_min_image (fun p => slackT K L f.natDegree g.natDegree w x y p) hSne
  simp only [hS, mem_filter] at hp₀S
  refine no_relation_peilin hf hg hx hy hxw hyw hlone hw hA hB hparX hparY ?_ ?_
    hp₀S.1 hp₀S.2 ?_
  · intro i j hij t ht hht s hs hhs
    exact hrows i j hij t ht hht s hs hhs
  · exact fun p hp _ => hpos p hp
  · intro p hp hne hc
    have hmem : p ∈ S := by simp only [hS, mem_filter]; exact ⟨hp, hc⟩
    exact lt_of_le_of_ne (hmin p hmem) (hinj p₀ hp₀S.1 p hp (Ne.symm hne))

end JSP773.DSec1
