import JSP773.DGeneric
import JSP773.DRecord

/-!
# Appendix D §4.2: no ties of slack inside one parity class

Write `ρ = n/m = p/q` in lowest terms.  Two columns of one parity class have even differences of
both coordinates `I, J` of (4), so equal slacks force `2q ∣ J - J'`.  When the columns of the class
have `J` inside an interval shorter than `2q`, that forces `J = J'`, hence equal columns.  This is
the tie-freeness that Peilin's `generic` test needs.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

/-- The first coordinate of (4). -/
def Iof (K x : ℕ) (c : ℕ × ℕ × ℕ) : ℤ := ((c.1 : ℤ) - x) * K - x - c.2.1

/-- The second coordinate of (4). -/
def Jof (L w y : ℕ) (c : ℕ × ℕ × ℕ) : ℤ := ((w : ℤ) - c.1 - y) * L - y - c.2.2

lemma slackT_eq_IJ (K L m n w x y : ℕ) (c : ℕ × ℕ × ℕ) :
    slackT K L m n w x y c = m * Iof K x c + n * Jof L w y c := by
  simp only [slackT, Iof, Jof]

/-- Columns of one parity class have an even difference of first coordinates. -/
lemma even_Iof {K x u a a' r r' b b' : ℕ} (h : (a + K * r) % 2 = u % 2) (h' : (a' + K * r') % 2 = u % 2) :
    ∃ α : ℤ, Iof K x (r, a, b) - Iof K x (r', a', b') = 2 * α := by
  have hd : (2 : ℤ) ∣ ((a : ℤ) + (K : ℤ) * r) - ((a' : ℤ) + (K : ℤ) * r') := by
    have e : ((a + K * r : ℕ) : ℤ) = (a : ℤ) + (K : ℤ) * r := by push_cast; ring
    have e' : ((a' + K * r' : ℕ) : ℤ) = (a' : ℤ) + (K : ℤ) * r' := by push_cast; ring
    have h2 : ((a + K * r : ℕ) : ℤ) % 2 = ((a' + K * r' : ℕ) : ℤ) % 2 := by
      have : (a + K * r) % 2 = (a' + K * r') % 2 := by omega
      omega
    rw [e, e'] at h2
    omega
  obtain ⟨α, hα⟩ := hd
  refine ⟨α - ((a : ℤ) - a'), ?_⟩
  simp only [Iof]
  linarith [hα]

/-- Columns of one parity class have an even difference of second coordinates. -/
lemma even_Jof {L w y v b b' r r' a a' : ℕ} (hr : r ≤ w) (hr' : r' ≤ w)
    (h : (b + L * (w - r)) % 2 = v % 2) (h' : (b' + L * (w - r')) % 2 = v % 2) :
    ∃ β : ℤ, Jof L w y (r, a, b) - Jof L w y (r', a', b') = 2 * β := by
  have hd : (2 : ℤ) ∣ ((b : ℤ) + (L : ℤ) * ((w : ℤ) - r)) - ((b' : ℤ) + (L : ℤ) * ((w : ℤ) - r')) := by
    have e : ((b + L * (w - r) : ℕ) : ℤ) = (b : ℤ) + (L : ℤ) * ((w : ℤ) - r) := by
      push_cast [Nat.cast_sub hr]; ring
    have e' : ((b' + L * (w - r') : ℕ) : ℤ) = (b' : ℤ) + (L : ℤ) * ((w : ℤ) - r') := by
      push_cast [Nat.cast_sub hr']; ring
    have h2 : ((b + L * (w - r) : ℕ) : ℤ) % 2 = ((b' + L * (w - r') : ℕ) : ℤ) % 2 := by
      have : (b + L * (w - r)) % 2 = (b' + L * (w - r')) % 2 := by omega
      omega
    rw [e, e'] at h2
    omega
  obtain ⟨β, hβ⟩ := hd
  refine ⟨β - ((b : ℤ) - b'), ?_⟩
  simp only [Jof]
  linarith [hβ]

/-- **No ties.** With `n q = m p`, `p` and `q` coprime, equal slacks of two columns of one parity
class whose `J` coordinates lie in an interval shorter than `2q` force equal `J`. -/
theorem Jof_eq_of_slackT_eq {K L m n w x y u v q pp : ℕ} (hq : 0 < q) (hpq : Nat.Coprime pp q)
    (hmn : n * q = m * pp) (hm : 0 < m)
    {c c' : ℕ × ℕ × ℕ} (hw : c.1 ≤ w) (hw' : c'.1 ≤ w)
    (hX : (c.2.1 + K * c.1) % 2 = u % 2) (hX' : (c'.2.1 + K * c'.1) % 2 = u % 2)
    (hY : (c.2.2 + L * (w - c.1)) % 2 = v % 2) (hY' : (c'.2.2 + L * (w - c'.1)) % 2 = v % 2)
    (hspread : |Jof L w y c - Jof L w y c'| < 2 * q)
    (heq : slackT K L m n w x y c = slackT K L m n w x y c') :
    Jof L w y c = Jof L w y c' := by
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  obtain ⟨α, hα⟩ := even_Iof (x := x) (b := b) (b' := b') hX hX'
  obtain ⟨β, hβ⟩ := even_Jof (y := y) (a := a) (a' := a') hw hw' hY hY'
  rw [slackT_eq_IJ, slackT_eq_IJ] at heq
  -- `m (I - I') = n (J' - J)`, so `q (I - I') = p (J' - J)` after multiplying by `q`
  have h1 : (m : ℤ) * (Iof K x (r, a, b) - Iof K x (r', a', b'))
      = (n : ℤ) * (Jof L w y (r', a', b') - Jof L w y (r, a, b)) := by linarith
  have hcast : (n : ℤ) * q = (m : ℤ) * pp := by exact_mod_cast hmn
  have key : (q : ℤ) * (2 * α) = (pp : ℤ) * (-(2 * β)) := by
    have h2 : (m : ℤ) * ((q : ℤ) * (2 * α)) = (m : ℤ) * ((pp : ℤ) * (-(2 * β))) :=
      calc (m : ℤ) * ((q : ℤ) * (2 * α)) = (q : ℤ) * ((m : ℤ) * (2 * α)) := by ring
        _ = (q : ℤ) * ((m : ℤ) * (Iof K x (r, a, b) - Iof K x (r', a', b'))) := by rw [← hα]
        _ = (q : ℤ) * ((n : ℤ) * (Jof L w y (r', a', b') - Jof L w y (r, a, b))) := by rw [h1]
        _ = ((n : ℤ) * q) * (Jof L w y (r', a', b') - Jof L w y (r, a, b)) := by ring
        _ = ((m : ℤ) * pp) * (Jof L w y (r', a', b') - Jof L w y (r, a, b)) := by rw [hcast]
        _ = (m : ℤ) * ((pp : ℤ) * (-(2 * β))) := by rw [← hβ]; ring
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_left_cancel₀ hm0 h2
  -- hence `q ∣ β`, so `2 q ∣ J - J'`
  have hdvd : (q : ℤ) ∣ β := by
    have h3 : (q : ℤ) ∣ (pp : ℤ) * β := ⟨-α, by linarith [key]⟩
    have hcop : IsCoprime (q : ℤ) (pp : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa using hpq.symm
    exact hcop.dvd_of_dvd_mul_left h3
  obtain ⟨γ, hγ⟩ := hdvd
  have hJJ : Jof L w y (r, a, b) - Jof L w y (r', a', b') = 2 * (q : ℤ) * γ := by
    rw [hβ, hγ]; ring
  rw [hJJ] at hspread
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hγ0 : γ = 0 := by
    by_contra h
    have h1 : (1 : ℤ) ≤ |γ| := Int.one_le_abs h
    have h2 : (2 : ℤ) * q ≤ |2 * (q : ℤ) * γ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * (q : ℤ))]
      nlinarith
    linarith
  rw [hγ0, mul_zero] at hJJ
  linarith [hJJ]

/-- Equal slacks force equal columns, once `J` determines the exponents `r` and `b`. -/
theorem eq_of_slackT_eq {K L m n w x y u v q pp : ℕ} (hq : 0 < q) (hpq : Nat.Coprime pp q)
    (hmn : n * q = m * pp) (hm : 0 < m)
    {c c' : ℕ × ℕ × ℕ} (hw : c.1 ≤ w) (hw' : c'.1 ≤ w)
    (hX : (c.2.1 + K * c.1) % 2 = u % 2) (hX' : (c'.2.1 + K * c'.1) % 2 = u % 2)
    (hY : (c.2.2 + L * (w - c.1)) % 2 = v % 2) (hY' : (c'.2.2 + L * (w - c'.1)) % 2 = v % 2)
    (hspread : |Jof L w y c - Jof L w y c'| < 2 * q)
    (hJdet : Jof L w y c = Jof L w y c' → c.1 = c'.1 ∧ c.2.2 = c'.2.2)
    (heq : slackT K L m n w x y c = slackT K L m n w x y c') : c = c' := by
  have hJ := Jof_eq_of_slackT_eq (u := u) (v := v) (x := x) hq hpq hmn hm hw hw' hX hX' hY hY'
    hspread heq
  obtain ⟨hr, hb⟩ := hJdet hJ
  rw [slackT_eq_IJ, slackT_eq_IJ, hJ] at heq
  have hm0 : ((m : ℤ)) ≠ 0 := by exact_mod_cast hm.ne'
  have hI : Iof K x c = Iof K x c' := by
    refine mul_left_cancel₀ hm0 ?_
    linarith
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at hr hb
  subst hr; subst hb
  simp only [Iof] at hI
  have ha : (a : ℤ) = a' := by linarith
  have ha' : a = a' := by exact_mod_cast ha
  subst ha'
  rfl

section test

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Peilin's generic test (§4.2).**  In one parity class, if every column has slack positive at
the left limit `K/(L+1)` of (1) and nonnegative at the right limit `(K+1)/L`, no two columns share a
`J` coordinate, all those coordinates lie in an interval shorter than `2q` where `n q = m p` with
`p, q` coprime, and the class has more columns than Peilin's count `Erows`, then the configuration
is impossible. -/
theorem generic_test {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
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
    (hcard : Erows K L u v w x y < Cols.card) : False := by
  have hm : (0 : ℤ) < f.natDegree := by exact_mod_cast hf
  have hpos : ∀ c ∈ Cols, 0 < slackT K L f.natDegree g.natDegree w x y c := by
    intro c hc
    rw [slackT_eq_IJ]
    refine JSP773.DCheck.endpoint_pos (Ld := (L : ℤ) + 1) (Ln := (K : ℤ)) (Hd := (L : ℤ)) (Hn := (K : ℤ) + 1)
      (by positivity) (by exact_mod_cast hL0) hm hρH hρL (le_of_lt (hlf c hc)) (hrt c hc) ?_ ?_
    · have h1 := hlf c hc
      have h2 := hrt c hc
      have hL' : (0 : ℤ) < L := by exact_mod_cast hL0
      nlinarith
    · intro _; exact hlf c hc
  refine generic_no_relation hf hg hx hy hxw hyw hlone hw hA hB hparX hparY hpos ?_
    (lt_of_le_of_lt (card_rowSet_le K L u v w x y) hcard)
  intro c hc c' hc' hne heq
  exact hne (eq_of_slackT_eq (u := u) (v := v) (y := y) hq hpq hmn hf (hw c hc) (hw c' hc')
    (hparX c hc) (hparX c' hc') (hparY c hc) (hparY c' hc') (hspread c hc c' hc')
    (hJdet c hc c' hc') heq)

end test

end JSP773.DSec1
