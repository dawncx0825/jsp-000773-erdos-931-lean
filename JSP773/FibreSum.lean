import Mathlib

/-!
# Sums over the fibres of a polynomial map

For a polynomial `f` of degree `d ≥ 1` over an algebraically closed field and a polynomial `h`,
`fsum f h x` is the sum of `h` over the roots of `f - x`, with multiplicity. We show it is a
polynomial in `x` of degree `≤ deg h / d`, with explicit top coefficient when `d ∣ deg h`.
This is the "average over fibres" used throughout Peilin's power separation and Appendix A.
-/

noncomputable section

namespace JSP773.Fibre

open Polynomial

variable {k : Type*} [Field k]

/-- The monic product `∏_{t ∈ s} (X - t)`. -/
def prodX (s : Multiset k) : k[X] := (s.map fun t => X - C t).prod

lemma prodX_cons (t : k) (s : Multiset k) : prodX (t ::ₘ s) = (X - C t) * prodX s := by
  simp [prodX]

lemma prodX_monic (s : Multiset k) : (prodX s).Monic :=
  monic_multiset_prod_of_monic _ _ fun t _ => monic_X_sub_C t

lemma prodX_natDegree (s : Multiset k) : (prodX s).natDegree = Multiset.card s :=
  natDegree_multiset_prod_X_sub_C_eq_card s

/-- The residue identity: `c · P' ≡ R (mod P)` with `R` of degree `< card s` and top coefficient
`∑_{t ∈ s} c(t)`. -/
theorem residue (c : k[X]) (s : Multiset k) :
    ∃ Q R : k[X], c * derivative (prodX s) = Q * prodX s + R ∧
      (∀ i, Multiset.card s ≤ i → R.coeff i = 0) ∧
      R.coeff (Multiset.card s - 1) = (s.map fun t => c.eval t).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [prodX], by simp, by simp⟩
  | cons t s ih =>
    obtain ⟨Q, R, hQR, hRv, hRc⟩ := ih
    set P := prodX s
    have hdiv : c = (X - C t) * (c /ₘ (X - C t)) + C (c.eval t) := by
      have := modByMonic_add_div c (X - C t)
      rw [modByMonic_X_sub_C_eq_C_eval] at this
      linear_combination -this
    refine ⟨c /ₘ (X - C t) + Q, C (c.eval t) * P + R * (X - C t), ?_, ?_, ?_⟩
    · rw [prodX_cons, derivative_mul]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      linear_combination (prodX s) * hdiv + (X - C t) * hQR
    · intro i hi
      simp only [Multiset.card_cons] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [coeff_add, coeff_C_mul, coeff_mul_X_sub_C, hRv j (by omega), hRv (j + 1) (by omega),
        coeff_eq_zero_of_natDegree_lt (by rw [prodX_natDegree]; omega)]
      ring
    · simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | hpos
      · have hR : R = 0 := by
          ext i; rw [hRv i (by rw [h0]; omega), coeff_zero]
        have hs : s = 0 := Multiset.card_eq_zero.mp h0
        subst hs
        simp [hR, P, prodX]
      · obtain ⟨j, hj⟩ : ∃ j, Multiset.card s = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
        rw [hj, coeff_add, coeff_C_mul, coeff_mul_X_sub_C, hRv (j + 1) (by omega)]
        have h1 : P.coeff (j + 1) = 1 := by
          rw [← hj, ← prodX_natDegree]; exact (prodX_monic s).coeff_natDegree
        rw [h1, ← hRc, hj]
        simp

/-- Sum of `h` over the roots of `f - x`, with multiplicity. -/
def fsum (f h : k[X]) (x : k) : k := ((f - C x).roots.map fun t => h.eval t).sum

variable [IsAlgClosed k]

lemma fiber_factor {f : k[X]} (hf : 1 ≤ f.natDegree) (x : k) :
    C f.leadingCoeff * prodX (f - C x).roots = f - C x ∧
      Multiset.card (f - C x).roots = f.natDegree := by
  have hdeg : (C x).degree < f.degree :=
    degree_C_le.trans_lt (by
      rw [degree_eq_natDegree (by rintro rfl; simp at hf)]; exact_mod_cast hf)
  have hlc : (f - C x).leadingCoeff = f.leadingCoeff := leadingCoeff_sub_of_degree_lt hdeg
  have hcard : Multiset.card (f - C x).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_sub_C]
  refine ⟨?_, hcard⟩
  have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f - C x)
    (by rw [hcard, natDegree_sub_C])
  rw [hlc] at this
  exact this

lemma fiber_residue {f : k[X]} (hf : 1 ≤ f.natDegree) (c : k[X]) (hc : c.natDegree < f.natDegree)
    (x : k) :
    ∃ Q R : k[X], c * derivative f = Q * (f - C x) + C f.leadingCoeff * R ∧
      (∀ i, f.natDegree ≤ i → R.coeff i = 0) ∧ R.coeff (f.natDegree - 1) = fsum f c x ∧
      (Q = 0 ∨ Q.natDegree + 2 ≤ f.natDegree) := by
  obtain ⟨hfac, hcard⟩ := fiber_factor hf x
  obtain ⟨Q, R, hQR, hRv, hRc⟩ := residue c (f - C x).roots
  rw [hcard] at hRv hRc
  have hder : derivative f = C f.leadingCoeff * derivative (prodX (f - C x).roots) := by
    rw [← derivative_C_mul, hfac, derivative_sub, derivative_C, sub_zero]
  have hE : c * derivative f = Q * (f - C x) + C f.leadingCoeff * R := by
    rw [hder]; linear_combination (C f.leadingCoeff) * hQR + Q * hfac
  refine ⟨Q, R, hE, hRv, hRc, ?_⟩
  by_cases hQ : Q = 0
  · exact Or.inl hQ
  right
  have hf0 : f - C x ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have hR : R.natDegree ≤ f.natDegree - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hRv N (by omega)
  have h1 : (Q * (f - C x)).natDegree ≤ max (c.natDegree + (f.natDegree - 1)) (f.natDegree - 1) := by
    have : Q * (f - C x) = c * derivative f - C f.leadingCoeff * R := by rw [hE]; ring
    rw [this]
    refine (natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add le_rfl (natDegree_derivative_le f))
    · exact (natDegree_C_mul_le _ _).trans hR
  rw [natDegree_mul hQ hf0, natDegree_sub_C] at h1
  omega

theorem fsum_const {f c : k[X]} (hf : 1 ≤ f.natDegree) (hc : c.natDegree < f.natDegree)
    (x x' : k) : fsum f c x = fsum f c x' := by
  obtain ⟨Q, R, hE, hRv, hRc, hQ⟩ := fiber_residue hf c hc x
  obtain ⟨Q', R', hE', hRv', hRc', hQ'⟩ := fiber_residue hf c hc x'
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hbd : ∀ (P : k[X]) (a : k), (P = 0 ∨ P.natDegree + 2 ≤ f.natDegree) →
      (P * C a).natDegree ≤ f.natDegree - 1 := by
    intro P a h
    rcases h with rfl | h
    · simp
    · exact (natDegree_mul_C_le _ _).trans (by omega)
  have hRd : ∀ S : k[X], (∀ i, f.natDegree ≤ i → S.coeff i = 0) → S.natDegree ≤ f.natDegree - 1 :=
    fun S hS => natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hS N (by omega)
  have hQQ : Q = Q' := by
    by_contra hne
    have hD : Q - Q' ≠ 0 := sub_ne_zero.mpr hne
    have hEq : (Q - Q') * f = Q * C x - Q' * C x' + C f.leadingCoeff * (R' - R) := by
      linear_combination hE' - hE
    have h1 := congrArg natDegree hEq
    rw [natDegree_mul hD hf0] at h1
    have h2 : (Q * C x - Q' * C x' + C f.leadingCoeff * (R' - R)).natDegree ≤ f.natDegree - 1 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le (hbd Q x hQ) (hbd Q' x' hQ'))) ((natDegree_C_mul_le _ _).trans ?_))
      exact (natDegree_sub_le _ _).trans (max_le (hRd R' hRv') (hRd R hRv))
    omega
  subst hQQ
  have hE2 : Q * (C x' - C x) + C f.leadingCoeff * R = C f.leadingCoeff * R' := by
    linear_combination hE' - hE
  have hc2 := congrArg (fun P => P.coeff (f.natDegree - 1)) hE2
  simp only [coeff_add, coeff_C_mul, ← C_sub, coeff_mul_C] at hc2
  have hQc : Q.coeff (f.natDegree - 1) = 0 := by
    rcases hQ with rfl | h
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hQc, zero_mul, zero_add, hRc, hRc'] at hc2
  exact mul_left_cancel₀ hℓ hc2

lemma eval_of_mem_roots {f : k[X]} (hf : 1 ≤ f.natDegree) {x t : k} (ht : t ∈ (f - C x).roots) :
    f.eval t = x := by
  have hf0 : f - C x ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have := (mem_roots hf0).mp ht
  simpa [sub_eq_zero] using this

lemma fsum_add (f h₁ h₂ : k[X]) (x : k) : fsum f (h₁ + h₂) x = fsum f h₁ x + fsum f h₂ x := by
  simp [fsum, Multiset.sum_map_add]

lemma fsum_mul_self {f : k[X]} (hf : 1 ≤ f.natDegree) (q : k[X]) (x : k) :
    fsum f (f * q) x = x * fsum f q x := by
  unfold fsum
  rw [Multiset.sum_map_mul_left.symm]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  rw [eval_mul, eval_of_mem_roots hf ht]

lemma fsum_C {f : k[X]} (hf : 1 ≤ f.natDegree) (a : k) (x : k) :
    fsum f (C a) x = f.natDegree * a := by
  simp [fsum, (fiber_factor hf x).2]

/-- Fibre sums are polynomial in the level, of degree `≤ deg h / deg f`, with the expected top
coefficient. -/
theorem fsum_poly {f : k[X]} (hf : 1 ≤ f.natDegree) (h : k[X]) :
    ∃ T : k[X], T.natDegree ≤ h.natDegree / f.natDegree ∧ (∀ x, fsum f h x = T.eval x) ∧
      (f.natDegree ∣ h.natDegree → T.coeff (h.natDegree / f.natDegree) =
        f.natDegree * h.leadingCoeff / f.leadingCoeff ^ (h.natDegree / f.natDegree)) := by
  set d := f.natDegree with hd
  have hf0 : f ≠ 0 := by rintro rfl; simp [d] at hf
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  rcases lt_or_ge n d with hlt | hge
  · refine ⟨C (fsum f h 0), by simp, fun x => ?_, fun hdv => ?_⟩
    · rw [eval_C]; exact fsum_const hf (by omega) x 0
    · have hn0 : n = 0 := Nat.eq_zero_of_dvd_of_lt hdv hlt
      subst hn0
      rw [eq_C_of_natDegree_eq_zero hn]
      simp [fsum_C hf, d]
  · set f₀ := f * C f.leadingCoeff⁻¹ with hf₀
    have hm : f₀.Monic := monic_mul_leadingCoeff_inv hf0
    have hd₀ : f₀.natDegree = d := by rw [hf₀, natDegree_mul_C (inv_ne_zero hℓ)]
    have hne1 : f₀ ≠ 1 := by intro e; rw [e, natDegree_one] at hd₀; omega
    set r := h %ₘ f₀
    set q := C f.leadingCoeff⁻¹ * (h /ₘ f₀)
    have hr : r.natDegree < d := hd₀ ▸ natDegree_modByMonic_lt h hm hne1
    have hdecomp : h = r + f * q := by
      have := modByMonic_add_div h f₀
      rw [← this, hf₀]; ring
    have hq0 : (h /ₘ f₀).natDegree = n - d := by rw [natDegree_divByMonic h hm, hn, hd₀]
    have hqd : q.natDegree = n - d := by rw [natDegree_C_mul (inv_ne_zero hℓ), hq0]
    obtain ⟨Tq, hTd, hTe, hTc⟩ := ih (n - d) (by omega) q hqd
    have hdiv : n / d = (n - d) / d + 1 := Nat.div_eq_sub_div (by omega) hge
    refine ⟨C (fsum f r 0) + X * Tq, ?_, fun x => ?_, fun hdv => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      rw [hdiv]
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_X]
      omega
    · conv_lhs => rw [hdecomp]
      rw [fsum_add, fsum_mul_self hf, hTe, fsum_const hf hr x 0]
      simp
    · rw [hdiv, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, hTc (Nat.dvd_sub hdv dvd_rfl)]
      have hlq : q.leadingCoeff = f.leadingCoeff⁻¹ * h.leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C,
          leadingCoeff_divByMonic_of_monic hm (by
            rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (by rintro rfl; simp at hn; omega),
              hd₀, hn]; exact_mod_cast hge)]
      rw [hlq, pow_succ]
      field_simp

end JSP773.Fibre
