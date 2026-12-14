import JSP773.Final

/-! The curve reduction at a fixed pair of lengths. This permits a statement
about the original set of pairs without a hypothesis on all diagonal lengths. -/
namespace JSP773
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
open MvPolynomial JSP773.Glue

theorem finite_of_pair {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (hcore : IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) :
    (Sol k ℓ).Finite := by
  obtain ⟨ps, hps, hfin⟩ := reduce_to_curves k ℓ hℓ hk
  have hcurve : ∀ p ∈ ps, {q : ℕ × ℕ | q.1 + k ≤ q.2 ∧
      (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧ eval (pt q.1 q.2) p = 0}.Finite := by
    intro p hp
    obtain ⟨s, rfl, hs⟩ := hps p hp
    have := functionFieldTheory
    obtain ⟨-, O₂, t, hO, ht, a, m, pf, pg, hpf, hpg, hc⟩ := exceptional_param k ℓ (by omega) (by omega) s hs
    obtain ⟨Z, hZ, hsub⟩ := sols_subset_param k ℓ hO ht a m pf pg hpf hpg
    have param : (ParamSet k ℓ a m pf pg).Finite := by
      by_cases hA : numPoly k a m pf = 0
      · convert Set.finite_empty
        ext ⟨x, y⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, -, τ, hτ, hx, -⟩
        exact paramSet_empty_of_numPoly_eq_zero hA x τ hτ hx
      by_cases hB : numPoly ℓ a m pg = 0
      · convert Set.finite_empty
        ext ⟨x, y⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, -, τ, hτ, -, hy⟩
        exact paramSet_empty_of_numPoly_eq_zero hB y τ hτ hy
      have hbad := exceptional_badSet k ℓ (by omega) (by omega) s hs O₂ t ht a m pf pg hpf hpg hc hA hB
      by_contra hinf
      obtain ⟨C₀⟩ := exists_curve hℓ hk hA hB hbad hinf
      obtain ⟨N₀, -, -⟩ := C₀.normal'
      obtain ⟨C₁, hgen₁⟩ := exists_curve_gen hℓ N₀
      obtain ⟨N₁, hgen, -⟩ := C₁.normal'
      obtain ⟨C₂, hrat₂⟩ := exists_curve_rat hℓ N₁ (hgen hgen₁)
      obtain ⟨N₂, -, hrat⟩ := C₂.normal'
      exact classify hℓ hk hcore N₂ (hrat hrat₂)
    refine (param.union hZ).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hpr, hev⟩
    exact hsub ⟨hxy, sol_of_locus s (by simp at hxy ⊢; omega) hpr hev⟩
  refine (hfin.union (ps.finite_toSet.biUnion hcurve)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hpf⟩
  have hpf' : (blk k x).primeFactors = (blk ℓ y).primeFactors := hpf
  by_cases hall : ∀ p ∈ ps, eval (pt x y) p ≠ 0
  · exact Or.inl ⟨by omega, hpf', hall⟩
  · push Not at hall
    obtain ⟨p, hp, h0⟩ := hall
    exact Or.inr (Set.mem_biUnion hp ⟨hxy, hpf', h0⟩)

end JSP773
