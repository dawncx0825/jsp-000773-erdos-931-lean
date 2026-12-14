import JSP773.DGenericGen
import JSP773.DTies

/-!
# Appendix D §4.2: the tie-free generic test, over `PeilinExcl`

`generic_test_gen` is `DTies.generic_test` with the two degrees abstracted to `m`, `n` and the §1
exclusion taken as the hypothesis `PeilinExcl 𝕜 K L m n`.  `generic_test_of_lone` recovers
`DTies.generic_test` verbatim; `generic_test_two` is the Laurent instance.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem generic_test_gen {Cols : Finset (ℕ × ℕ × ℕ)} {K L m n u v w x y A B q pp : ℕ}
    (hf : 1 ≤ m) (hg : 1 ≤ n)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    (hexcl : PeilinExcl 𝕜 K L m n)
    (hw : ∀ c ∈ Cols, c.1 ≤ w) (hA : ∀ c ∈ Cols, c.2.1 < A) (hB : ∀ c ∈ Cols, c.2.2 < B)
    (hparX : ∀ c ∈ Cols, (c.2.1 + K * c.1) % 2 = u % 2)
    (hparY : ∀ c ∈ Cols, (c.2.2 + L * (w - c.1)) % 2 = v % 2)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * m ≤ n * ((L : ℤ) + 1))
    (hρH : (n : ℤ) * L < ((K : ℤ) + 1) * m)
    (hlf : ∀ c ∈ Cols, 0 < Iof K x c * ((L : ℤ) + 1) + Jof L w y c * K)
    (hrt : ∀ c ∈ Cols, 0 ≤ Iof K x c * L + Jof L w y c * ((K : ℤ) + 1))
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : n * q = m * pp)
    (hspread : ∀ c ∈ Cols, ∀ c' ∈ Cols, |Jof L w y c - Jof L w y c'| < 2 * q)
    (hJdet : ∀ c ∈ Cols, ∀ c' ∈ Cols, Jof L w y c = Jof L w y c' → c.1 = c'.1 ∧ c.2.2 = c'.2.2)
    (hcard : Erows K L u v w x y < Cols.card) : False := by
  have hm : (0 : ℤ) < m := by exact_mod_cast hf
  have hpos : ∀ c ∈ Cols, 0 < slackT K L m n w x y c := by
    intro c hc
    rw [slackT_eq_IJ]
    refine JSP773.DCheck.endpoint_pos (Ld := (L : ℤ) + 1) (Ln := (K : ℤ)) (Hd := (L : ℤ)) (Hn := (K : ℤ) + 1)
      (by positivity) (by exact_mod_cast hL0) hm hρH hρL (le_of_lt (hlf c hc)) (hrt c hc) ?_ ?_
    · have h1 := hlf c hc
      have h2 := hrt c hc
      have hL' : (0 : ℤ) < L := by exact_mod_cast hL0
      nlinarith
    · intro _; exact hlf c hc
  refine generic_no_relation_gen hx hy hxw hyw hexcl hw hA hB hparX hparY hpos ?_
    (lt_of_le_of_lt (card_rowSet_le K L u v w x y) hcard)
  intro c hc c' hc' hne heq
  exact hne (eq_of_slackT_eq (u := u) (v := v) (y := y) hq hpq hmn hf (hw c hc) (hw c' hc')
    (hparX c hc) (hparX c' hc') (hparY c hc) (hparY c' hc') (hspread c hc c' hc')
    (hJdet c hc c' hc') heq)

/-- One-pole instance: recovers `DTies.generic_test`. -/
theorem generic_test_of_lone {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {Cols : Finset (ℕ × ℕ × ℕ)} {K L u v w x y A B q pp : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hw : ∀ c ∈ Cols, c.1 ≤ w) (hA : ∀ c ∈ Cols, c.2.1 < A) (hB : ∀ c ∈ Cols, c.2.2 < B)
    (hparX : ∀ c ∈ Cols, (c.2.1 + K * c.1) % 2 = u % 2)
    (hparY : ∀ c ∈ Cols, (c.2.2 + L * (w - c.1)) % 2 = v % 2)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * f.natDegree ≤ g.natDegree * ((L : ℤ) + 1))
    (hρH : (g.natDegree : ℤ) * L < ((K : ℤ) + 1) * f.natDegree)
    (hlf : ∀ c ∈ Cols, 0 < Iof K x c * ((L : ℤ) + 1) + Jof L w y c * K)
    (hrt : ∀ c ∈ Cols, 0 ≤ Iof K x c * L + Jof L w y c * ((K : ℤ) + 1))
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : g.natDegree * q = f.natDegree * pp)
    (hspread : ∀ c ∈ Cols, ∀ c' ∈ Cols, |Jof L w y c - Jof L w y c'| < 2 * q)
    (hJdet : ∀ c ∈ Cols, ∀ c' ∈ Cols, Jof L w y c = Jof L w y c' → c.1 = c'.1 ∧ c.2.2 = c'.2.2)
    (hcard : Erows K L u v w x y < Cols.card) : False :=
  generic_test_gen hf hg hx hy hxw hyw (peilinExcl_of_lone hf hg hlone)
    hw hA hB hparX hparY hL0 hρL hρH hlf hrt hq hpq hmn hspread hJdet hcard

/-- Laurent instance of the tie-free generic test. -/
theorem generic_test_two {F G : 𝕜[X]} {Cols : Finset (ℕ × ℕ × ℕ)}
    {K L m n u v w x y A B q pp : ℕ} (hf : 1 ≤ m) (hg : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg K) F m (K + 1)).eval τ = 0 ↔ (gridL (pg L) G n (L + 1)).eval τ = 0))
    (hw : ∀ c ∈ Cols, c.1 ≤ w) (hA : ∀ c ∈ Cols, c.2.1 < A) (hB : ∀ c ∈ Cols, c.2.2 < B)
    (hparX : ∀ c ∈ Cols, (c.2.1 + K * c.1) % 2 = u % 2)
    (hparY : ∀ c ∈ Cols, (c.2.2 + L * (w - c.1)) % 2 = v % 2)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * m ≤ n * ((L : ℤ) + 1))
    (hρH : (n : ℤ) * L < ((K : ℤ) + 1) * m)
    (hlf : ∀ c ∈ Cols, 0 < Iof K x c * ((L : ℤ) + 1) + Jof L w y c * K)
    (hrt : ∀ c ∈ Cols, 0 ≤ Iof K x c * L + Jof L w y c * ((K : ℤ) + 1))
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : n * q = m * pp)
    (hspread : ∀ c ∈ Cols, ∀ c' ∈ Cols, |Jof L w y c - Jof L w y c'| < 2 * q)
    (hJdet : ∀ c ∈ Cols, ∀ c' ∈ Cols, Jof L w y c = Jof L w y c' → c.1 = c'.1 ∧ c.2.2 = c'.2.2)
    (hcard : Erows K L u v w x y < Cols.card) : False :=
  generic_test_gen hf hg hx hy hxw hyw (peilinExcl_two hf hg hF hG hF0 hG0 hmatch)
    hw hA hB hparX hparY hL0 hρL hρH hlf hrt hq hpq hmn hspread hJdet hcard

end JSP773.DSec1
