import JSP773.FibreSum

/-!
# Appendix A: the Laurent trace layer for the two-pole pencil

This file builds the prerequisite that the Appendix A milestones M2 (`(ℓ-1)·n < k·m`) and
M3 (`m = n` impossible) both rest on: the *Laurent traces* of the pencil

  `A i = F + i·X^m`,   `deg F = 2m`,  `F(0) ≠ 0`,  `m ≥ 1`,

i.e. the sums of `A(t)/t^j` over the marked points `t` (the roots of `A i`, with multiplicity).
It follows **plan_A §8.3(ii)** (the route that §9.1 ruled in; the "root product" route of
§0–§7 — `tfsum_poly` — was wrong, its degree bound ignored the `t^{sh}` denominator).

## Conventions and sign

* The level is a field element `x`, and `pencil F m x = F + C x · X^m`, so the marked points of
  the cloud's `TwoPoleData.matching` at `i : ℕ` are `fib F m (i : 𝕜)`.  **This is the opposite
  sign to plan_A §8.3(ii)**, which parametrises the pencil as `F - x·X^m` (and `f = F/X^m` takes
  the value `-x` on `fib F m x`).  Consequence: the *slopes* below are the negatives of the ones
  in plan_A, while every `x²`-coefficient (`κ₀ = 2m³c²` in particular) is unchanged.
* Everything stays in `𝕜[X]`, with Laurent behaviour encoded as a pointwise `c.eval t / t ^ j`
  (legitimate: `F(0) ≠ 0` forces `0 ∉ fib`).  This is plan_A §9.3's recommendation: `JSP773.RF`
  is for "order" language, fibres/traces/counting stay polynomial.  No `RatFunc` is used here.
* Hypotheses are spelled `(hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)` so that
  `TwoPoleData.m_pos`, `.degF`, `.F0` pass directly; for the `G`-side pencil use
  `le_trans D.m_pos D.m_le`, `.degG`, `.G0` (`1 ≤ n` is not a field of `TwoPoleData`).

## Structure of the proof (plan_A §8.3(ii))

* step (a), the base range `|e| ≤ m`: `tr_sub_base`, proved by wrapping the cloud's
  `JSP773.Fibre.residue` (`FibreSum.lean:34`), exactly as `Fibre.fsum_const` does for the
  one-pole fibre `f - C x`;
* the mirror `t ↦ t⁻¹`: `roots_reflect` (Mathlib has **no** lemma relating the roots of
  `Polynomial.reverse`/`reflect` to those of the original — plan_A §8.6 searched; so it is proved
  here), which turns a negative exponent for `F` into a positive one for `reflect (2m) F`;
* step (b), one recursion step: `tr_affine_of_lt` (middle range `m < e < 2m`) and `tr_quad`
  (`e = 2m`), using `F(t) = -x·t^m` on the fibre;
* the two statements M2/M3 consume: `ltr_affine` (`d = 1`) and `ltr_quadratic` (`d = 2`), and
  their specialisations `hsum_one`, `hsum_two` to `H = c·Δ_F/X^m`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace JSP773.EqB

open Polynomial

namespace LTr

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

/-! ### Definitions -/

/-- The member of the pencil at level `x`: `A_x = F + x·X^m`.  For `x = (i : 𝕜)` this is the
factor `A i` of `numPoly k 0 m F` used by `TwoPoleData.matching`. -/
def pencil (F : 𝕜[X]) (m : ℕ) (x : 𝕜) : 𝕜[X] := F + C x * X ^ m

/-- The marked points at level `x`: the roots of `A_x`, with multiplicity (`2m` of them). -/
def fib (F : 𝕜[X]) (m : ℕ) (x : 𝕜) : Multiset 𝕜 := (pencil F m x).roots

/-- The plain trace `∑_{t ∈ fib} c(t)`. -/
def tr (F : 𝕜[X]) (m : ℕ) (c : 𝕜[X]) (x : 𝕜) : 𝕜 := ((fib F m x).map fun t => c.eval t).sum

/-- The Laurent trace `∑_{t ∈ fib} c(t)/t^j`.  (`0 ∉ fib`, so this is the honest value of the
Laurent polynomial `c/X^j` at the marked points.) -/
def ltr (F : 𝕜[X]) (m : ℕ) (c : 𝕜[X]) (j : ℕ) (x : 𝕜) : 𝕜 :=
  ((fib F m x).map fun t => c.eval t / t ^ j).sum

/-- The power sum `∑_{t ∈ fib} t^e`, `e : ℤ` (plan_A's `p_e`). -/
def psum (F : 𝕜[X]) (m : ℕ) (e : ℤ) (x : 𝕜) : 𝕜 := ((fib F m x).map fun t => t ^ e).sum

/-- The shared ramification numerator `Δ_F = X·F' - m·F` of plan_A §2.1(a). -/
def ram (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

/-! ### Elementary facts about the pencil -/

section Basic

variable {F : 𝕜[X]} {m : ℕ}

lemma eval_pencil (x t : 𝕜) : (pencil F m x).eval t = F.eval t + x * t ^ m := by
  simp [pencil]

lemma pencil_coeff_zero (hm : 1 ≤ m) (x : 𝕜) : (pencil F m x).coeff 0 = F.coeff 0 := by
  simp [pencil, coeff_X_pow, show (0 : ℕ) ≠ m by omega]

lemma pencil_coeff_two (hm : 1 ≤ m) (x : 𝕜) : (pencil F m x).coeff (2 * m) = F.coeff (2 * m) := by
  simp [pencil, coeff_X_pow, show 2 * m ≠ m by omega]

lemma F_ne_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) : F ≠ 0 := by
  rintro rfl; simp at hF; omega

lemma lc_ne_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) : F.leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (F_ne_zero hm hF)

lemma pencil_natDegree (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    (pencil F m x).natDegree = 2 * m := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine (natDegree_add_le _ _).trans (max_le (le_of_eq hF) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp; omega)
  · rw [pencil_coeff_two hm, ← hF, coeff_natDegree]
    exact lc_ne_zero hm hF

lemma pencil_ne_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) : pencil F m x ≠ 0 := by
  intro h
  have := pencil_natDegree hm hF x
  rw [h, natDegree_zero] at this
  omega

lemma pencil_leadingCoeff (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    (pencil F m x).leadingCoeff = F.leadingCoeff := by
  rw [leadingCoeff, pencil_natDegree hm hF, pencil_coeff_two hm, ← hF, coeff_natDegree]

lemma fib_card (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    Multiset.card (fib F m x) = 2 * m := by
  rw [fib, IsAlgClosed.card_roots_eq_natDegree, pencil_natDegree hm hF]

/-- `C (lc F) · ∏_{t ∈ fib} (X - t) = A_x`. -/
lemma fib_factor (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    C F.leadingCoeff * Fibre.prodX (fib F m x) = pencil F m x := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := pencil F m x)
    (by rw [← fib]; rw [fib_card hm hF, pencil_natDegree hm hF])
  rwa [pencil_leadingCoeff hm hF] at h

lemma eval_eq_zero_of_mem {x t : 𝕜} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (ht : t ∈ fib F m x) : F.eval t + x * t ^ m = 0 := by
  have := (mem_roots (pencil_ne_zero hm hF x)).mp ht
  rwa [IsRoot, eval_pencil] at this

lemma ne_zero_of_mem_fib {x t : 𝕜} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    (ht : t ∈ fib F m x) : t ≠ 0 := by
  rintro rfl
  have := eval_eq_zero_of_mem hm hF ht
  rw [zero_pow (by omega), mul_zero, add_zero] at this
  exact h0 this

/-- The engine of the two-pole count (plan_A §2.1(a)): `Δ_F` does not depend on the level. -/
lemma ram_pencil (hm : 1 ≤ m) (x : 𝕜) :
    X * derivative (pencil F m x) - C (m : 𝕜) * pencil F m x = ram F m := by
  have hx : X * derivative (C x * X ^ m) = C (m : 𝕜) * (C x * X ^ m) := by
    rw [derivative_C_mul, derivative_X_pow]
    rw [show (X : 𝕜[X]) * (C x * (C (m : 𝕜) * X ^ (m - 1))) =
      C (m : 𝕜) * (C x * (X ^ (m - 1) * X)) by ring, ← pow_succ,
      Nat.sub_add_cancel hm]
  rw [ram, pencil, derivative_add, mul_add, mul_add, hx]
  ring

end Basic

/-! ### Linearity of the traces -/

section Linear

variable {F : 𝕜[X]} {m : ℕ}

lemma tr_add (c₁ c₂ : 𝕜[X]) (x : 𝕜) :
    tr F m (c₁ + c₂) x = tr F m c₁ x + tr F m c₂ x := by
  simp [tr, Multiset.sum_map_add]

lemma tr_sub (c₁ c₂ : 𝕜[X]) (x : 𝕜) :
    tr F m (c₁ - c₂) x = tr F m c₁ x - tr F m c₂ x := by
  simp [tr, Multiset.sum_map_sub]

lemma tr_C_mul (γ : 𝕜) (c : 𝕜[X]) (x : 𝕜) : tr F m (C γ * c) x = γ * tr F m c x := by
  unfold tr
  simp only [eval_mul, eval_C]
  exact Multiset.sum_map_mul_left

lemma ltr_zero (c : 𝕜[X]) (x : 𝕜) : ltr F m c 0 x = tr F m c x := by
  simp [ltr, tr]

/-- On the fibre `F(t) = -x·t^m`, which is the recursion of plan_A §8.3(ii)(b). -/
lemma tr_self (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (x : 𝕜) :
    tr F m F x = -x * tr F m (X ^ m) x := by
  unfold tr
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have h := eval_eq_zero_of_mem hm hF ht
  simp only [eval_pow, eval_X]
  linear_combination h

end Linear

/-! ### Step (a): the base range `|e| ≤ m` -/

/-- plan_A §8.3(ii)(a).  For a numerator of degree `≤ m` the trace is affine in the level, with
slope `-(m/lc F)·c_m`.  (plan_A, with the opposite sign convention for the level, gets
`+m/lc F`.)  Proved by wrapping the cloud's `Fibre.residue`. -/
theorem tr_sub_base {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    {c : 𝕜[X]} (hc : c.natDegree ≤ m) (x y : 𝕜) :
    tr F m c x - tr F m c y = -((m : 𝕜) * c.coeff m / F.leadingCoeff) * (x - y) := by
  set a := F.leadingCoeff with ha
  have ha0 : a ≠ 0 := lc_ne_zero hm hF
  -- the residue data at a level, with its degree bounds and top coefficients
  have key : ∀ z : 𝕜, ∃ Q R : 𝕜[X],
      c * derivative (pencil F m z) = Q * pencil F m z + C a * R ∧
      R.natDegree ≤ 2 * m - 1 ∧ R.coeff (2 * m - 1) = tr F m c z ∧
      Q.natDegree ≤ m - 1 ∧ Q.coeff (m - 1) = 2 * (m : 𝕜) * c.coeff m := by
    intro z
    obtain ⟨Q, R, hQR, hRv, hRc⟩ := Fibre.residue c (fib F m z)
    rw [fib_card hm hF] at hRv hRc
    have hfac := fib_factor hm hF z
    have hder : derivative (pencil F m z) = C a * derivative (Fibre.prodX (fib F m z)) := by
      rw [← hfac, derivative_C_mul]
    have hE : c * derivative (pencil F m z) = Q * pencil F m z + C a * R := by
      rw [hder]; linear_combination (C a) * hQR + Q * hfac
    have hRd : R.natDegree ≤ 2 * m - 1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hRv N (by omega)
    have hPd := pencil_natDegree hm hF z
    have hPne := pencil_ne_zero hm hF z
    -- `deg Q ≤ m - 1`
    have hQd : Q.natDegree ≤ m - 1 := by
      rcases eq_or_ne Q 0 with rfl | hQ
      · simp
      have h1 : (Q * pencil F m z).natDegree ≤ 3 * m - 1 := by
        have he : Q * pencil F m z = c * derivative (pencil F m z) - C a * R := by
          rw [hE]; ring
        rw [he]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine natDegree_mul_le.trans ?_
          have := natDegree_derivative_le (pencil F m z)
          omega
        · exact (natDegree_C_mul_le _ _).trans (by omega)
      rw [natDegree_mul hQ hPne, hPd] at h1
      omega
    -- the top coefficient of `Q`
    have hQc : Q.coeff (m - 1) = 2 * (m : 𝕜) * c.coeff m := by
      have hdd : (derivative (pencil F m z)).natDegree ≤ 2 * m - 1 := by
        have := natDegree_derivative_le (pencil F m z); omega
      have h3 : (c * derivative (pencil F m z)).coeff (m + (2 * m - 1))
          = c.coeff m * (derivative (pencil F m z)).coeff (2 * m - 1) :=
        coeff_mul_add_eq_of_natDegree_le hc hdd
      have h4 : (Q * pencil F m z).coeff ((m - 1) + 2 * m)
          = Q.coeff (m - 1) * (pencil F m z).coeff (2 * m) :=
        coeff_mul_add_eq_of_natDegree_le hQd (le_of_eq hPd)
      have h5 : (C a * R).coeff (m + (2 * m - 1)) = 0 := by
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      have hderc : (derivative (pencil F m z)).coeff (2 * m - 1)
          = 2 * (m : 𝕜) * (pencil F m z).coeff (2 * m) := by
        rw [coeff_derivative, show 2 * m - 1 + 1 = 2 * m by omega,
          show ((2 * m - 1 : ℕ) : 𝕜) = 2 * (m : 𝕜) - 1 by
            rw [Nat.cast_sub (by omega)]; push_cast; ring]
        ring
      have hcf : (pencil F m z).coeff (2 * m) = a := by
        rw [pencil_coeff_two hm, ha, leadingCoeff, hF]
      have hEc := congrArg (fun p => Polynomial.coeff p (m + (2 * m - 1))) hE
      simp only [coeff_add] at hEc
      rw [h3, h5, show m + (2 * m - 1) = (m - 1) + 2 * m by omega, h4, hderc, hcf] at hEc
      refine mul_right_cancel₀ ha0 ?_
      linear_combination -hEc
    exact ⟨Q, R, hE, hRd, by rw [hRc]; rfl, hQd, hQc⟩
  obtain ⟨Q₁, R₁, hE₁, hRd₁, hRc₁, hQd₁, hQc₁⟩ := key x
  obtain ⟨Q₂, R₂, hE₂, hRd₂, hRc₂, hQd₂, hQc₂⟩ := key y
  set D : 𝕜[X] := C ((x - y) * (m : 𝕜)) * X ^ (m - 1) with hD
  set S : 𝕜[X] := C (x - y) * X ^ m with hS
  have hDd : D.natDegree ≤ m - 1 := (natDegree_C_mul_le _ _).trans (by simp)
  have hSd : S.natDegree ≤ m := (natDegree_C_mul_le _ _).trans (by simp)
  have hp : pencil F m x = pencil F m y + S := by
    simp only [pencil, hS, C_sub]
    ring
  have hd : derivative (pencil F m x) = derivative (pencil F m y) + D := by
    simp only [pencil, hD, derivative_add, derivative_C_mul, derivative_X_pow, C_mul, C_sub]
    ring
  have hcomb : (Q₁ - Q₂) * pencil F m x = c * D - Q₂ * S - C a * (R₁ - R₂) := by
    linear_combination hE₂ - hE₁ - Q₂ * hp + c * hd
  -- the quotients agree
  have hQeq : Q₁ = Q₂ := by
    by_contra hne
    have hne' : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
    have h1 : ((Q₁ - Q₂) * pencil F m x).natDegree ≤ 2 * m - 1 := by
      rw [hcomb]
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by omega)
      · exact (natDegree_C_mul_le _ _).trans (by
          refine (natDegree_sub_le _ _).trans ?_
          omega)
    rw [natDegree_mul hne' (pencil_ne_zero hm hF x), pencil_natDegree hm hF] at h1
    omega
  subst hQeq
  -- compare the coefficient of `X^{2m-1}`
  have hfin : C a * (R₁ - R₂) = c * D - Q₁ * S := by
    rw [sub_self, zero_mul] at hcomb
    linear_combination hcomb
  have hc1 : (c * D).coeff (2 * m - 1) = c.coeff m * D.coeff (m - 1) := by
    rw [show 2 * m - 1 = m + (m - 1) by omega]
    exact coeff_mul_add_eq_of_natDegree_le hc hDd
  have hc2 : (Q₁ * S).coeff (2 * m - 1) = Q₁.coeff (m - 1) * S.coeff m := by
    rw [show 2 * m - 1 = (m - 1) + m by omega]
    exact coeff_mul_add_eq_of_natDegree_le hQd₁ hSd
  have hDc : D.coeff (m - 1) = (x - y) * (m : 𝕜) := by
    rw [hD, coeff_C_mul, coeff_X_pow_self, mul_one]
  have hSc : S.coeff m = x - y := by
    rw [hS, coeff_C_mul, coeff_X_pow_self, mul_one]
  have hco := congrArg (fun p => Polynomial.coeff p (2 * m - 1)) hfin
  simp only [coeff_C_mul, coeff_sub] at hco
  rw [hc1, hc2, hDc, hSc, hQc₁, hRc₁, hRc₂] at hco
  refine mul_left_cancel₀ ha0 ?_
  field_simp
  linear_combination hco

/-! ### The mirror `t ↦ t⁻¹`

Mathlib has **no** lemma relating the roots of `Polynomial.reverse`/`reflect` to those of the
original (plan_A §8.6: searched for and not found), so `roots_reflect` is proved here.  It turns a
negative exponent for `F` into a positive one for `reflect (2m) F`, which satisfies the same three
hypotheses with `leadingCoeff` and `eval 0` swapped; this is what makes the layer symmetric and
lets step (a) above serve both ends. -/

section Mirror

variable {F : 𝕜[X]} {m : ℕ}

/-- `reflect` of a product of linear factors with nonzero roots.  Only the existence of the
constant matters, so it is not computed. -/
private lemma reflect_prodX (s : Multiset 𝕜) (hs : (0 : 𝕜) ∉ s) :
    ∃ κ : 𝕜, κ ≠ 0 ∧
      reflect (Multiset.card s) (Fibre.prodX s) = C κ * Fibre.prodX (s.map (·⁻¹)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [Fibre.prodX]⟩
  | cons t s ih =>
    have ht : t ≠ 0 := fun h => hs (h ▸ Multiset.mem_cons_self t s)
    have hs' : (0 : 𝕜) ∉ s := fun h => hs (Multiset.mem_cons_of_mem h)
    obtain ⟨κ, hκ, hrec⟩ := ih hs'
    have hCt : reflect 1 (C t : 𝕜[X]) = C t * X := by
      simp
    have h1 : reflect 1 ((X : 𝕜[X]) - C t) = C (-t) * (X - C t⁻¹) := by
      have h2 : C (-t) * C t⁻¹ = (-1 : 𝕜[X]) := by
        rw [← C_mul, show -t * t⁻¹ = -1 by field_simp]
        simp
      rw [reflect_sub, reflect_one_X, hCt, mul_sub, h2, map_neg]
      ring
    have hcard : Multiset.card (t ::ₘ s) = 1 + Multiset.card s := by
      rw [Multiset.card_cons]; omega
    refine ⟨-t * κ, mul_ne_zero (neg_ne_zero.mpr ht) hκ, ?_⟩
    rw [Fibre.prodX_cons, hcard,
      reflect_mul _ _ (natDegree_X_sub_C_le t) (le_of_eq (Fibre.prodX_natDegree s)), hrec, h1,
      Multiset.map_cons, Fibre.prodX_cons, C_mul, map_neg]
    ring

/-- The roots of `reflect N p` are the inverses of the roots of `p` (`p(0) ≠ 0`, `deg p = N`). -/
theorem roots_reflect {p : 𝕜[X]} {N : ℕ} (hN : p.natDegree = N) (h0 : p.coeff 0 ≠ 0) :
    (reflect N p).roots = p.roots.map (·⁻¹) := by
  have hp : p ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  have hcard : Multiset.card p.roots = N := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hN]
  have hfac : C p.leadingCoeff * Fibre.prodX p.roots = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hN])
  have hmem : (0 : 𝕜) ∉ p.roots := by
    intro h
    exact h0 (by rw [coeff_zero_eq_eval_zero]; exact isRoot_of_mem_roots h)
  obtain ⟨κ, hκ, hrefl⟩ := reflect_prodX p.roots hmem
  rw [hcard] at hrefl
  have hR : reflect N p = C (p.leadingCoeff * κ) * Fibre.prodX (p.roots.map (·⁻¹)) := by
    conv_lhs => rw [← hfac]
    rw [reflect_C_mul, hrefl, C_mul, mul_assoc]
  rw [hR, roots_C_mul _ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hκ)]
  simpa [Fibre.prodX] using roots_multiset_prod_X_sub_C (p.roots.map (·⁻¹))

/-- Reversing the pencil reverses `F` and keeps the level. -/
lemma reflect_pencil (hm : 1 ≤ m) (x : 𝕜) :
    reflect (2 * m) (pencil F m x) = pencil (reflect (2 * m) F) m x := by
  have h : reflect (2 * m) (C x * X ^ m : 𝕜[X]) = C x * X ^ m := by
    rw [reflect_C_mul_X_pow, revAt_le (by omega), show 2 * m - m = m by omega]
  rw [pencil, pencil, reflect_add, h]

lemma coeff_reflect_le {i : ℕ} (hi : i ≤ 2 * m) :
    (reflect (2 * m) F).coeff i = F.coeff (2 * m - i) := by
  rw [coeff_reflect, revAt_le hi]

lemma reflect_natDegree (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) :
    (reflect (2 * m) F).natDegree = 2 * m := by
  refine le_antisymm (natDegree_reflect_le.trans (by rw [hF]; simp)) (le_natDegree_of_ne_zero ?_)
  rw [coeff_reflect_le (le_refl _), Nat.sub_self, coeff_zero_eq_eval_zero]
  exact h0

lemma reflect_leadingCoeff (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) :
    (reflect (2 * m) F).leadingCoeff = F.eval 0 := by
  rw [leadingCoeff, reflect_natDegree hm hF h0, coeff_reflect_le (le_refl _), Nat.sub_self,
    coeff_zero_eq_eval_zero]

lemma reflect_eval_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (reflect (2 * m) F).eval 0 = F.leadingCoeff := by
  rw [← coeff_zero_eq_eval_zero, coeff_reflect_le (Nat.zero_le _), Nat.sub_zero, leadingCoeff, hF]

lemma reflect_eval_zero_ne (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (reflect (2 * m) F).eval 0 ≠ 0 := by
  rw [reflect_eval_zero hm hF]; exact lc_ne_zero hm hF

/-- The marked points of the reversed pencil are the inverses of the marked points. -/
lemma fib_reflect (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) (x : 𝕜) :
    fib (reflect (2 * m) F) m x = (fib F m x).map (·⁻¹) := by
  rw [fib, ← reflect_pencil hm, fib]
  exact roots_reflect (pencil_natDegree hm hF x)
    (by rw [pencil_coeff_zero hm, coeff_zero_eq_eval_zero]; exact h0)

lemma eval_reflect {c : 𝕜[X]} {j : ℕ} (hc : c.natDegree ≤ j) {t : 𝕜} (ht : t ≠ 0) :
    (reflect j c).eval t⁻¹ = c.eval t / t ^ j := by
  letI := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (RingHom.id 𝕜) t j c hc
  rw [invOf_eq_inv, eval₂_id, eval₂_id] at h
  rw [eq_div_iff (pow_ne_zero j ht), h]

/-- **The mirror.**  A Laurent trace for `F` is a plain trace for the reversed pencil, whose
`leadingCoeff` is `F(0)` and whose value at `0` is `lc F`.  This is what carries plan_A §8.3(ii)'s
"负指数对 `F.reverse` 用同一结论". -/
theorem ltr_eq_tr_reflect (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {c : 𝕜[X]} {j : ℕ} (hc : c.natDegree ≤ j) (x : 𝕜) :
    ltr F m c j x = tr (reflect (2 * m) F) m (reflect j c) x := by
  rw [tr, fib_reflect hm hF h0, Multiset.map_map, ltr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  simp only [Function.comp_apply]
  exact (eval_reflect hc (ne_zero_of_mem_fib hm hF h0 ht)).symm

end Mirror

/-! ### Step (b): the one recursion step, and the degree `≤ 2` traces -/

section Recursion

variable {F : 𝕜[X]} {m : ℕ}

/-- `|e| < m`: the trace does not depend on the level (plan_A §8.3(ii)(a), `p_e` constant). -/
lemma tr_const_of_lt (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {c : 𝕜[X]} (hc : c.natDegree < m)
    (x y : 𝕜) : tr F m c x = tr F m c y := by
  have h := tr_sub_base hm hF (le_of_lt hc) x y
  rw [coeff_eq_zero_of_natDegree_lt hc, mul_zero, zero_div, neg_zero, zero_mul] at h
  exact sub_eq_zero.mp h

/-- The mirror of `tr_const_of_lt`: a Laurent trace with `deg c ≤ j < m` is constant. -/
lemma ltr_const_of_lt (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) {c : 𝕜[X]}
    {j : ℕ} (hcj : c.natDegree ≤ j) (hj : j < m) (x y : 𝕜) :
    ltr F m c j x = ltr F m c j y := by
  rw [ltr_eq_tr_reflect hm hF h0 hcj, ltr_eq_tr_reflect hm hF h0 hcj]
  exact tr_const_of_lt hm (reflect_natDegree hm hF h0)
    (lt_of_le_of_lt (natDegree_reflect_le.trans (max_le (le_refl j) hcj)) hj) x y

/-- plan_A §8.3(ii)(b), the middle range `m < e < 2m`: a numerator of degree `< 2m` gives an
**affine** trace.  Strong induction on the degree: splitting `F = F_lo + X^{2m-e}·F_hi` and using
`F(t) = -x·t^m` on the fibre, all correction terms land in the base range `|e| ≤ m`. -/
theorem tr_affine_of_lt (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {c : 𝕜[X]} (hc : c.natDegree < 2 * m) :
    ∃ u v : 𝕜, ∀ x, tr F m c x = u + v * x := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  suffices H : ∀ n : ℕ, n < 2 * m → ∀ c : 𝕜[X], c.natDegree ≤ n →
      ∃ u v : 𝕜, ∀ x, tr F m c x = u + v * x from H c.natDegree hc c (le_refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn c hcn
  rcases le_or_gt n m with hnm | hnm
  · -- the base range
    refine ⟨tr F m c 0, -((m : 𝕜) * c.coeff m / F.leadingCoeff), fun x => ?_⟩
    have h := tr_sub_base hm hF (hcn.trans hnm) x 0
    linear_combination h
  -- the recursion step: peel off the leading term of `c` against `F /ₘ X^{2m-n}`
  have hmono : (X ^ (2 * m - n) : 𝕜[X]).Monic := monic_X_pow _
  have hne1 : (X ^ (2 * m - n) : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  set s := 2 * m - n with hs
  set Flo := F %ₘ (X ^ s : 𝕜[X]) with hFlo
  set Fhi := F /ₘ (X ^ s : 𝕜[X]) with hFhi
  have hsplit : Flo + X ^ s * Fhi = F := modByMonic_add_div F (X ^ s)
  have hlod : Flo.natDegree < s := by
    have h := natDegree_modByMonic_lt F hmono hne1
    rwa [natDegree_X_pow] at h
  have hhid : Fhi.natDegree = n := by
    rw [hFhi, natDegree_divByMonic F hmono, natDegree_X_pow, hF]
    omega
  have hhic : Fhi.coeff n = F.leadingCoeff := by
    have h := congrArg (fun p => Polynomial.coeff p (2 * m)) hsplit
    simp only [coeff_add] at h
    rw [coeff_eq_zero_of_natDegree_lt (show Flo.natDegree < 2 * m by omega), zero_add,
      show 2 * m = n + s by omega, coeff_X_pow_mul] at h
    rw [h, leadingCoeff, hF, show 2 * m = n + s by omega]
  -- the two constants coming from the base range
  obtain ⟨u1, hu1⟩ : ∃ u, ∀ x : 𝕜, tr F m (X ^ (n - m)) x = u :=
    ⟨tr F m (X ^ (n - m)) 0,
      fun x => tr_const_of_lt hm hF (by rw [natDegree_X_pow]; omega) x 0⟩
  obtain ⟨u2, hu2⟩ : ∃ u, ∀ x : 𝕜, ltr F m Flo s x = u :=
    ⟨ltr F m Flo s 0, fun x => ltr_const_of_lt hm hF h0 (le_of_lt hlod) (by omega) x 0⟩
  -- the trace of `F /ₘ X^s` is affine
  have hkey : ∀ x : 𝕜, tr F m Fhi x = -x * u1 - u2 := by
    intro x
    have hpt : ∀ t ∈ fib F m x,
        Fhi.eval t = -x * (X ^ (n - m) : 𝕜[X]).eval t - Flo.eval t / t ^ s := by
      intro t ht
      have ht0 := ne_zero_of_mem_fib hm hF h0 ht
      have hev := eval_eq_zero_of_mem hm hF ht
      have hsp := congrArg (fun p => Polynomial.eval t p) hsplit
      simp only [eval_add, eval_mul, eval_pow, eval_X] at hsp
      have hts : t ^ s ≠ 0 := pow_ne_zero s ht0
      have hpow : t ^ (n - m) * t ^ s = t ^ m := by
        rw [← pow_add]; congr 1; omega
      simp only [eval_pow, eval_X]
      field_simp
      linear_combination hsp + hev + x * hpow
    calc tr F m Fhi x
        = ((fib F m x).map fun t =>
            -x * (X ^ (n - m) : 𝕜[X]).eval t - Flo.eval t / t ^ s).sum :=
          congrArg Multiset.sum (Multiset.map_congr rfl hpt)
      _ = -x * tr F m (X ^ (n - m)) x - ltr F m Flo s x := by
          rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left]; rfl
      _ = -x * u1 - u2 := by rw [hu1, hu2]
  -- the remainder has smaller degree
  set γ := c.coeff n / F.leadingCoeff with hγ
  have hcd : (c - C γ * Fhi).natDegree ≤ n - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rcases eq_or_lt_of_le (show n ≤ N by omega) with rfl | hNn
    · rw [coeff_sub, coeff_C_mul, hhic, hγ, div_mul_cancel₀ _ ha0, sub_self]
    · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hNn)
      exact (natDegree_sub_le _ _).trans
        (max_le hcn ((natDegree_C_mul_le _ _).trans (le_of_eq hhid)))
  obtain ⟨u3, v3, hu3⟩ := ih (n - 1) (by omega) (by omega) (c - C γ * Fhi) hcd
  refine ⟨-(γ * u2) + u3, -(γ * u1) + v3, fun x => ?_⟩
  have hdec : tr F m c x = γ * tr F m Fhi x + tr F m (c - C γ * Fhi) x := by
    rw [← tr_C_mul, ← tr_add]
    congr 1
    ring
  rw [hdec, hkey x, hu3 x]
  ring

/-- plan_A §8.3(ii)(b), `e = 2m`: a numerator of degree `≤ 2m` gives a **quadratic** trace, whose
`x²`-coefficient is `m·c_{2m}/(lc F)²`.  (Divide `c` by `F` and use `F(t) = -x·t^m`.) -/
theorem tr_quad (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {c : 𝕜[X]} (hc : c.natDegree ≤ 2 * m) :
    ∃ u v : 𝕜, ∀ x, tr F m c x
      = u + v * x + ((m : 𝕜) * c.coeff (2 * m) / F.leadingCoeff ^ 2) * x ^ 2 := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hFc : F.coeff (2 * m) = F.leadingCoeff := by rw [leadingCoeff, hF]
  set γ := c.coeff (2 * m) / F.leadingCoeff with hγ
  have hcd : (c - C γ * F).natDegree < 2 * m := by
    have hle : (c - C γ * F).natDegree ≤ 2 * m - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
      rcases eq_or_lt_of_le (show 2 * m ≤ N by omega) with rfl | hNn
      · rw [coeff_sub, coeff_C_mul, hFc, hγ, div_mul_cancel₀ _ ha0, sub_self]
      · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hNn)
        exact (natDegree_sub_le _ _).trans
          (max_le hc ((natDegree_C_mul_le _ _).trans (le_of_eq hF)))
    omega
  obtain ⟨u3, v3, hu3⟩ := tr_affine_of_lt hm hF h0 hcd
  have hXm : ∀ x : 𝕜, tr F m (X ^ m) x = tr F m (X ^ m) 0 + -((m : 𝕜) / F.leadingCoeff) * x := by
    intro x
    have h := tr_sub_base hm hF (le_of_eq (natDegree_X_pow m)) x 0
    rw [coeff_X_pow_self] at h
    rw [mul_one] at h
    linear_combination h
  refine ⟨u3, v3 - γ * tr F m (X ^ m) 0, fun x => ?_⟩
  have hdec : tr F m c x = γ * tr F m F x + tr F m (c - C γ * F) x := by
    rw [← tr_C_mul, ← tr_add]
    congr 1
    ring
  rw [hdec, tr_self hm hF, hXm x, hu3 x, hγ]
  field_simp
  ring

end Recursion

/-! ### The two statements M2 and M3 are built on -/

section Main

variable {F : 𝕜[X]} {m : ℕ}

/-- Splitting a Laurent trace at `X^j`: the high part is a plain trace, the low part is a plain
trace for the reversed pencil. -/
private lemma ltr_split (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    (A : 𝕜[X]) {j : ℕ} (hj : 1 ≤ j) (x : 𝕜) :
    ltr F m A j x = tr F m (A /ₘ (X ^ j : 𝕜[X])) x + ltr F m (A %ₘ (X ^ j : 𝕜[X])) j x := by
  have hmono : (X ^ j : 𝕜[X]).Monic := monic_X_pow j
  have hne1 : (X ^ j : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  have hsplit : A %ₘ (X ^ j : 𝕜[X]) + X ^ j * (A /ₘ (X ^ j : 𝕜[X])) = A :=
    modByMonic_add_div A (X ^ j)
  have hpt : ∀ t ∈ fib F m x, A.eval t / t ^ j
      = (A /ₘ (X ^ j : 𝕜[X])).eval t + (A %ₘ (X ^ j : 𝕜[X])).eval t / t ^ j := by
    intro t ht
    have ht0 := ne_zero_of_mem_fib hm hF h0 ht
    have hts : t ^ j ≠ 0 := pow_ne_zero j ht0
    have hsp := congrArg (fun p => Polynomial.eval t p) hsplit
    simp only [eval_add, eval_mul, eval_pow, eval_X] at hsp
    field_simp
    linear_combination -hsp
  calc ltr F m A j x
      = ((fib F m x).map fun t =>
          (A /ₘ (X ^ j : 𝕜[X])).eval t + (A %ₘ (X ^ j : 𝕜[X])).eval t / t ^ j).sum :=
        congrArg Multiset.sum (Multiset.map_congr rfl hpt)
    _ = _ := by rw [Multiset.sum_map_add]; rfl

private lemma divByMonic_coeff_top (A : 𝕜[X]) (j d : ℕ) (hj : 1 ≤ j) (h : A.natDegree ≤ d + j) :
    (A /ₘ (X ^ j : 𝕜[X])).coeff d = A.coeff (d + j) := by
  have hmono : (X ^ j : 𝕜[X]).Monic := monic_X_pow j
  have hne1 : (X ^ j : 𝕜[X]) ≠ 1 := by
    intro hh
    have := congrArg natDegree hh
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  have hsplit : A %ₘ (X ^ j : 𝕜[X]) + X ^ j * (A /ₘ (X ^ j : 𝕜[X])) = A :=
    modByMonic_add_div A (X ^ j)
  have hlo : (A %ₘ (X ^ j : 𝕜[X])).natDegree < j := by
    have h := natDegree_modByMonic_lt A hmono hne1
    rwa [natDegree_X_pow] at h
  have hc := congrArg (fun p => Polynomial.coeff p (d + j)) hsplit
  simp only [coeff_add] at hc
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlo (by omega)), zero_add,
    coeff_X_pow_mul] at hc
  exact hc

private lemma modByMonic_coeff_zero (A : 𝕜[X]) (j : ℕ) (hj : 1 ≤ j) :
    (A %ₘ (X ^ j : 𝕜[X])).coeff 0 = A.coeff 0 := by
  have hmono : (X ^ j : 𝕜[X]).Monic := monic_X_pow j
  have hsplit : A %ₘ (X ^ j : 𝕜[X]) + X ^ j * (A /ₘ (X ^ j : 𝕜[X])) = A :=
    modByMonic_add_div A (X ^ j)
  have hc := congrArg (fun p => Polynomial.coeff p 0) hsplit
  simp only [coeff_add] at hc
  rw [mul_coeff_zero, show (X ^ j : 𝕜[X]).coeff 0 = 0 from by
    simp [coeff_X_pow, show (0 : ℕ) ≠ j by omega], zero_mul, add_zero] at hc
  exact hc

private lemma reflect_coeff_top (A : 𝕜[X]) (j : ℕ) : (reflect j A).coeff j = A.coeff 0 := by
  rw [coeff_reflect, revAt_le (le_refl j), Nat.sub_self]

/-- **Main statement, `d = 1`** (plan_A §8.3(ii) with `d = 1`).  For `deg A ≤ 2m` the Laurent
trace `∑_{A_x(t)=0} A(t)/t^m` is affine in the level, with slope
`-m·(A_{2m}/lc F + A_0/F(0))`.  (plan_A's `F - x·X^m` convention flips this sign.)
Used for `S₁`; with `A = (c·Δ_F)` the slope is `0`. -/
theorem ltr_affine (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {A : 𝕜[X]} (hA : A.natDegree ≤ 2 * m) :
    ∃ u : 𝕜, ∀ x, ltr F m A m x
      = u + -(m : 𝕜) * (A.coeff (2 * m) / F.leadingCoeff + A.coeff 0 / F.eval 0) * x := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hmono : (X ^ m : 𝕜[X]).Monic := monic_X_pow m
  have hne1 : (X ^ m : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  set Alo := A %ₘ (X ^ m : 𝕜[X]) with hAlo
  set Ahi := A /ₘ (X ^ m : 𝕜[X]) with hAhi
  have hlod : Alo.natDegree < m := by
    have h := natDegree_modByMonic_lt A hmono hne1
    rwa [natDegree_X_pow] at h
  have hhid : Ahi.natDegree ≤ m := by
    rw [hAhi, natDegree_divByMonic A hmono, natDegree_X_pow]
    omega
  have hhic : Ahi.coeff m = A.coeff (2 * m) := by
    rw [hAhi, divByMonic_coeff_top A m m hm (by omega), show m + m = 2 * m by omega]
  have hloc : (reflect m Alo).coeff m = A.coeff 0 := by
    rw [reflect_coeff_top, hAlo, modByMonic_coeff_zero A m hm]
  -- high part: the base range for `F`; low part: the base range for the reversed pencil
  refine ⟨tr F m Ahi 0 + tr (reflect (2 * m) F) m (reflect m Alo) 0, fun x => ?_⟩
  have h1 := tr_sub_base hm hF hhid x 0
  have h2 := tr_sub_base hm (reflect_natDegree hm hF h0)
    (show (reflect m Alo).natDegree ≤ m from natDegree_reflect_le.trans
      (max_le (le_refl m) (le_of_lt hlod))) x 0
  rw [reflect_leadingCoeff hm hF h0] at h2
  rw [ltr_split hm hF h0 A hm x, ← hAlo, ← hAhi,
    ltr_eq_tr_reflect hm hF h0 (show Alo.natDegree ≤ m from le_of_lt hlod)]
  rw [hhic] at h1
  rw [hloc] at h2
  field_simp at h1 h2 ⊢
  linear_combination (F.eval 0) * h1 + F.leadingCoeff * h2

/-- **Main statement, `d = 2`** (plan_A §8.3(ii) with `d = 2`, the case M2's `S₂` needs).  For
`deg A ≤ 4m` the Laurent trace `∑_{A_x(t)=0} A(t)/t^{2m}` is a quadratic polynomial in the level
whose `x²`-coefficient is `m·(A_{4m}/(lc F)² + A_0/F(0)²)` — the one coefficient plan_A §8.3(i)
needs for `κ₀`, and the one that is the same in both sign conventions. -/
theorem ltr_quadratic (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0)
    {A : 𝕜[X]} (hA : A.natDegree ≤ 4 * m) :
    ∃ u v : 𝕜, ∀ x, ltr F m A (2 * m) x
      = u + v * x
        + (m : 𝕜) * (A.coeff (4 * m) / F.leadingCoeff ^ 2 + A.coeff 0 / F.eval 0 ^ 2) * x ^ 2 := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hb0 : F.eval 0 ≠ 0 := h0
  have hmono : (X ^ (2 * m) : 𝕜[X]).Monic := monic_X_pow _
  have hne1 : (X ^ (2 * m) : 𝕜[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_one] at this
    omega
  set Alo := A %ₘ (X ^ (2 * m) : 𝕜[X]) with hAlo
  set Ahi := A /ₘ (X ^ (2 * m) : 𝕜[X]) with hAhi
  have hlod : Alo.natDegree < 2 * m := by
    have h := natDegree_modByMonic_lt A hmono hne1
    rwa [natDegree_X_pow] at h
  have hhid : Ahi.natDegree ≤ 2 * m := by
    rw [hAhi, natDegree_divByMonic A hmono, natDegree_X_pow]
    omega
  have hhic : Ahi.coeff (2 * m) = A.coeff (4 * m) := by
    rw [hAhi, divByMonic_coeff_top A (2 * m) (2 * m) (by omega) (by omega),
      show 2 * m + 2 * m = 4 * m by omega]
  have hloc : (reflect (2 * m) Alo).coeff (2 * m) = A.coeff 0 := by
    rw [reflect_coeff_top, hAlo, modByMonic_coeff_zero A (2 * m) (by omega)]
  obtain ⟨u1, v1, hu1⟩ := tr_quad hm hF h0 hhid
  obtain ⟨u2, v2, hu2⟩ := tr_quad hm (reflect_natDegree hm hF h0) (reflect_eval_zero_ne hm hF)
    (show (reflect (2 * m) Alo).natDegree ≤ 2 * m from
      natDegree_reflect_le.trans (max_le (le_refl _) (le_of_lt hlod)))
  rw [reflect_leadingCoeff hm hF h0, hloc] at hu2
  rw [hhic] at hu1
  refine ⟨u1 + u2, v1 + v2, fun x => ?_⟩
  rw [ltr_split hm hF h0 A (by omega) x, ← hAlo, ← hAhi,
    ltr_eq_tr_reflect hm hF h0 (show Alo.natDegree ≤ 2 * m from le_of_lt hlod), hu1 x, hu2 x]
  field_simp
  ring

end Main

/-! ### The form M2 uses: `H = c·Δ_F/X^m` -/

section Hsum

variable {F : 𝕜[X]} {m : ℕ}

lemma ram_natDegree_le (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (ram F m).natDegree ≤ 2 * m := by
  have hd : (derivative F).natDegree ≤ 2 * m - 1 := by
    have h := natDegree_derivative_le F
    rwa [hF] at h
  have h1 : (X * derivative F).natDegree ≤ 2 * m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega
  exact (natDegree_sub_le _ _).trans (max_le h1 ((natDegree_C_mul_le _ _).trans (le_of_eq hF)))

lemma ram_coeff_top (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (ram F m).coeff (2 * m) = (m : 𝕜) * F.leadingCoeff := by
  have h1 : (X * derivative F).coeff (2 * m) = 2 * (m : 𝕜) * F.leadingCoeff := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, coeff_X_mul, coeff_derivative,
      show 2 * m - 1 + 1 = 2 * m by omega,
      show ((2 * m - 1 : ℕ) : 𝕜) = 2 * (m : 𝕜) - 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      leadingCoeff, hF]
    ring
  rw [ram, coeff_sub, h1, coeff_C_mul, leadingCoeff, hF]
  ring

lemma ram_coeff_zero (hm : 1 ≤ m) : (ram F m).coeff 0 = -(m : 𝕜) * F.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ram, coeff_sub, mul_coeff_zero, mul_coeff_zero, coeff_X_zero,
    coeff_C_zero]
  ring

/-- `H` at a marked point: `H(t) = c·Δ_F(t)/t^m` (plan_A §2.1(e), §8.3(i); `c` is the constant of
the extremal identity, `c = lc(G)^{ℓ-1}/(n·lc(F)^k)`).  `Δ_F = X·F' - m·F` is the same for every
member of the pencil, by `ram_pencil`. -/
def hval (c : 𝕜) (F : 𝕜[X]) (m : ℕ) (t : 𝕜) : 𝕜 := c * (ram F m).eval t / t ^ m

/-- `S_h(x) = ∑_{A_x(t) = 0} H(t)^h`, the power sums of plan_A §8.2/§8.3 (`S₁`, `S₂` there,
summed over one `f`-fibre, i.e. one level of the pencil). -/
def htr (c : 𝕜) (F : 𝕜[X]) (m h : ℕ) (x : 𝕜) : 𝕜 :=
  ((fib F m x).map fun t => hval c F m t ^ h).sum

/-- `S₀ = 2m`: the number of marked points at each level. -/
theorem hsum_zero (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) (x : 𝕜) :
    htr c F m 0 x = 2 * (m : 𝕜) := by
  rw [htr]
  simp only [pow_zero]
  rw [Multiset.map_const', Multiset.sum_replicate, fib_card hm hF, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- **`S₁` is constant in the level** (plan_A §8.3(i): "双极点 S₁ 的斜率是 m·c′·(m + (−m)) = 0").
This is what makes `Tr.lin` hold with zero second difference. -/
theorem hsum_one (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) (c : 𝕜) :
    ∃ u : 𝕜, ∀ x, htr c F m 1 x = u := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  obtain ⟨u, hu⟩ := ltr_affine hm hF h0
    (A := C c * ram F m) ((natDegree_C_mul_le _ _).trans (ram_natDegree_le hm hF))
  refine ⟨u, fun x => ?_⟩
  have hA2 : (C c * ram F m).coeff (2 * m) = c * ((m : 𝕜) * F.leadingCoeff) := by
    rw [coeff_C_mul, ram_coeff_top hm hF]
  have hA0 : (C c * ram F m).coeff 0 = c * (-(m : 𝕜) * F.eval 0) := by
    rw [coeff_C_mul, ram_coeff_zero hm]
  have h := hu x
  rw [hA2, hA0] at h
  have hz : -(m : 𝕜) * (c * ((m : 𝕜) * F.leadingCoeff) / F.leadingCoeff
      + c * (-(m : 𝕜) * F.eval 0) / F.eval 0) = 0 := by
    field_simp
    ring
  rw [hz, zero_mul, add_zero] at h
  rw [← h, ltr, htr]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => by simp [hval])

/-- **`S₂` is quadratic with `x²`-coefficient `κ₀ = 2m³c²`** (plan_A §8.3(i)-(ii): `κ₀ = 2m·c²·m²`).
This is the only place the whole two-pole count needs the trace layer to be sharp: `κ₀ > 0`
(for `c ≠ 0` real) is the strictness of `Tr.conv` at the interior levels. -/
theorem hsum_two (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) (c : 𝕜) :
    ∃ u v : 𝕜, ∀ x, htr c F m 2 x = u + v * x + 2 * (m : 𝕜) ^ 3 * c ^ 2 * x ^ 2 := by
  have ha0 : F.leadingCoeff ≠ 0 := lc_ne_zero hm hF
  have hAd : ((C c * ram F m) ^ 2).natDegree ≤ 4 * m := by
    refine natDegree_pow_le.trans ?_
    have := (natDegree_C_mul_le c (ram F m)).trans (ram_natDegree_le hm hF)
    omega
  obtain ⟨u, v, hu⟩ := ltr_quadratic hm hF h0 hAd
  have hA2 : ((C c * ram F m) ^ 2).coeff (4 * m) = (c * ((m : 𝕜) * F.leadingCoeff)) ^ 2 := by
    rw [sq, show 4 * m = 2 * m + 2 * m by omega,
      coeff_mul_add_eq_of_natDegree_le
        ((natDegree_C_mul_le _ _).trans (ram_natDegree_le hm hF))
        ((natDegree_C_mul_le _ _).trans (ram_natDegree_le hm hF)),
      coeff_C_mul, ram_coeff_top hm hF, sq]
  have hA0 : ((C c * ram F m) ^ 2).coeff 0 = (c * (-(m : 𝕜) * F.eval 0)) ^ 2 := by
    rw [sq, mul_coeff_zero, coeff_C_mul, ram_coeff_zero hm, sq]
  refine ⟨u, v, fun x => ?_⟩
  have h := hu x
  rw [hA2, hA0] at h
  have hk : (m : 𝕜) * ((c * ((m : 𝕜) * F.leadingCoeff)) ^ 2 / F.leadingCoeff ^ 2
      + (c * (-(m : 𝕜) * F.eval 0)) ^ 2 / F.eval 0 ^ 2) = 2 * (m : 𝕜) ^ 3 * c ^ 2 := by
    field_simp
    ring
  rw [hk] at h
  rw [← h, ltr, htr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => ?_)
  rw [hval, eval_pow, eval_mul, eval_C, div_pow, ← pow_mul, mul_comm m 2]

/-! ### Monomial power sums `∑ t^e`, `|e| ≤ 2m` -/

/-- The bridge from `psum` (`∑_{A_x(t)=0} t^e`, `e : ℤ`) to the Laurent traces above: take
`A = X^{2m+e}`, legitimate for `-2m ≤ e`.  With `ltr_quadratic` this gives plan_A's `p_e` for
`|e| ≤ 2m` as a quadratic in the level whose `x²`-coefficient is `m/(lc F)²` at `e = 2m`,
`m/F(0)²` at `e = -2m` and `0` for `|e| < 2m`.  (The finer bound `deg ≤ ⌊|e|/m⌋` is **not** read
off this bridge: for `|e| ≤ m` use `tr_const_of_lt` / `ltr_const_of_lt` and `tr_sub_base`, and for
`m < |e| < 2m` use `tr_affine_of_lt` — via `A = X^{m+e}` and `ltr_affine` on the mirror side.) -/
theorem psum_eq_ltr (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (h0 : F.eval 0 ≠ 0) {e : ℤ}
    (he : -(2 * m : ℤ) ≤ e) (x : 𝕜) :
    psum F m e x = ltr F m (X ^ (2 * (m : ℤ) + e).toNat) (2 * m) x := by
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have ht0 := ne_zero_of_mem_fib hm hF h0 ht
  rw [eval_pow, eval_X, eq_div_iff (pow_ne_zero _ ht0), ← zpow_natCast t (2 * (m : ℤ) + e).toNat,
    Int.toNat_of_nonneg (by omega), ← zpow_natCast t (2 * m), zpow_add₀ ht0]
  push_cast
  ring

end Hsum

end LTr

end JSP773.EqB
