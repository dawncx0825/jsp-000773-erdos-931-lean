import JSP773.DCount
import JSP773.DPeilinGen

/-!
# Appendix D §4.2: the generic test, over `PeilinExcl`

`DGeneric.generic_no_relation` uses `f` and `g` only through their degrees and through one final
application of `no_relation_peilin`.  `generic_no_relation_gen` is the same statement with the two
degrees abstracted to `m`, `n` and that application replaced by the hypothesis
`PeilinExcl 𝕜 K L m n`, so the generic test is available in both the polynomial and the Laurent
case.  `generic_no_relation_of_lone` recovers `DGeneric.generic_no_relation` verbatim and
`generic_no_relation_two` is the Laurent instance.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Generic test**, with the §1 exclusion as a hypothesis.  More columns than equations, all
slacks positive and no two equal, is impossible. -/
theorem generic_no_relation_gen {Cols : Finset (ℕ × ℕ × ℕ)} {K L m n u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    (hexcl : PeilinExcl 𝕜 K L m n)
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hpos : ∀ p ∈ Cols, 0 < slackT K L m n w x y p)
    (hinj : ∀ p ∈ Cols, ∀ q ∈ Cols, p ≠ q →
      slackT K L m n w x y p ≠ slackT K L m n w x y q)
    (hcard : (rowSet K L u v w x y).card < Cols.card) : False := by
  classical
  obtain ⟨c, ⟨p₁, hp₁, hc₁⟩, hzero, hrows⟩ := exists_relation (𝕜 := 𝕜) hcard
  set S := Cols.filter fun p => c p ≠ 0 with hS
  have hSne : S.Nonempty := ⟨p₁, by simp only [hS, mem_filter]; exact ⟨hp₁, hc₁⟩⟩
  obtain ⟨p₀, hp₀S, hmin⟩ :=
    S.exists_min_image (fun p => slackT K L m n w x y p) hSne
  simp only [hS, mem_filter] at hp₀S
  refine hexcl Cols c u v w x y A B hx hy hxw hyw hw hA hB hparX hparY ?_ ?_
    p₀ hp₀S.1 hp₀S.2 ?_
  · intro i j hij t ht hht s hs hhs
    exact hrows i j hij t ht hht s hs hhs
  · exact fun p hp _ => hpos p hp
  · intro p hp hne hc
    have hmem : p ∈ S := by simp only [hS, mem_filter]; exact ⟨hp, hc⟩
    exact lt_of_le_of_ne (hmin p hmem) (hinj p₀ hp₀S.1 p hp (Ne.symm hne))

/-- One-pole instance: recovers `DGeneric.generic_no_relation`. -/
theorem generic_no_relation_of_lone {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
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
    (hcard : (rowSet K L u v w x y).card < Cols.card) : False :=
  generic_no_relation_gen hx hy hxw hyw (peilinExcl_of_lone hf hg hlone) hw hA hB hparX hparY
    hpos hinj hcard

/-- Laurent instance of the generic test. -/
theorem generic_no_relation_two {F G : 𝕜[X]} {K L m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {Cols : Finset (ℕ × ℕ × ℕ)} {u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg K) F m (K + 1)).eval τ = 0 ↔ (gridL (pg L) G n (L + 1)).eval τ = 0))
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hpos : ∀ p ∈ Cols, 0 < slackT K L m n w x y p)
    (hinj : ∀ p ∈ Cols, ∀ q ∈ Cols, p ≠ q →
      slackT K L m n w x y p ≠ slackT K L m n w x y q)
    (hcard : (rowSet K L u v w x y).card < Cols.card) : False :=
  generic_no_relation_gen hx hy hxw hyw (peilinExcl_two hm hn hF hG hF0 hG0 hmatch)
    hw hA hB hparX hparY hpos hinj hcard

end JSP773.DSec1
