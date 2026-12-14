import JSP773.CurveFinite
import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Places
import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.CurveField
import OAI.NumberTheory.Vojta.Unbounded.Four.Normalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Stage 2b of JSP-000773: from the surface polynomial to finitely many exceptional curves

The solutions not bounded by the surface step lie on the zero set of a nonzero polynomial.
We split it into irreducible plane curves (in the shifted coordinates `u = x+1`, `v = y+1`).
On each curve which is not *exceptional*, `curve_finite` leaves finitely many solutions.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

/-- `x - 1` in the first chart coordinate. -/
def uf (s : Curve) : s.Fn := s.χ 0 - 1
/-- `y - 1` in the second chart coordinate. -/
def vf (s : Curve) : s.Fn := s.χ 1 - 1

/-- A curve on which the curve inequality does not give finiteness. -/
def Exceptional (k ℓ : ℕ) (s : Curve) : Prop :=
  ¬ (2 ≤ genus s.Fn ∨
    (deg (commonZeros (blockFn k (uf s) (vf s) 0) (blockFn ℓ (uf s) (vf s) 1)) : ℝ) <
      2 * (genus s.Fn : ℝ) - 2 +
        (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s))).ncard)

lemma adjoin_uv (s : Curve) : IntermediateField.adjoin K ({uf s, vf s} : Set s.Fn) = ⊤ := by
  apply s.eq_top
  intro i
  fin_cases i
  · have : s.χ 0 = uf s + 1 := by simp [uf]
    rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, this]
    exact add_mem (IntermediateField.subset_adjoin _ _ (by simp)) (one_mem _)
  · have : s.χ 1 = vf s + 1 := by simp [vf]
    rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, this]
    exact add_mem (IntermediateField.subset_adjoin _ _ (by simp)) (one_mem _)

/-- Lift of a locus point to a place, keeping regularity of the chart coordinates. -/
lemma exists_lift_reg [PlaceTheory] (s : Curve) {z : Fin 2 → K} (hz : z ∈ locus s.poly) :
    ∃ P : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn,
      (∀ i, P.Reg (s.χ i)) ∧ ∀ i, P.res (s.χ i) = z i := by
  let g := Ideal.Quotient.liftₐ s.ideal (aeval z) fun q hq ↦ by
    rw [aeval_eq_eval]
    exact (locus_subset_of_dvd (Ideal.mem_span_singleton.mp hq) hz).2
  obtain ⟨P, hP⟩ := exists_extends (IsScalarTower.toAlgHom K s.CoordRing s.Fn)
    (IsFractionRing.injective ..) g
  exact ⟨P, fun i ↦ (hP _).1, fun i ↦ (hP _).2.trans (aeval_X z i)⟩

/-- The shifted point of a solution. -/
def pt (x y : ℕ) : Fin 2 → K := ![(x : K) + 1, (y : K) + 1]

lemma U_pt (x y : ℕ) : U (pt x y) := by
  intro i
  fin_cases i <;> simp [coords, pt]
  · exact_mod_cast Nat.succ_ne_zero x
  · exact_mod_cast Nat.succ_ne_zero y
  · intro h
    have : ((x + y + 3 : ℕ) : K) = 0 := by push_cast; linear_combination -h
    exact (Nat.cast_ne_zero.mpr (by omega)) this

lemma sol_of_locus [PlaceTheory] (s : Curve) {k ℓ x y : ℕ} (hxy : x ≤ y)
    (hpf : (blk k x).primeFactors = (blk ℓ y).primeFactors)
    (h : eval (pt x y) s.poly = 0) : ∃ P, IsSol k ℓ (uf s) (vf s) P x y := by
  obtain ⟨P, hr, hres⟩ := exists_lift_reg s ⟨U_pt x y, h⟩
  refine ⟨P, P.reg_sub (hr 0) P.reg_one, P.reg_sub (hr 1) P.reg_one, ?_, ?_, hxy, hpf⟩
  · rw [uf, P.res_sub (hr 0) P.reg_one, hres, P.res_one]; simp [pt]
  · rw [vf, P.res_sub (hr 1) P.reg_one, hres, P.res_one]; simp [pt]

/-- Shift `X i ↦ X i - 1`. -/
def shiftHom : Poly →ₐ[K] Poly := aeval (fun i => X i - 1)
/-- Inverse shift. -/
def unshiftHom : Poly →ₐ[K] Poly := aeval (fun i => X i + 1)

lemma unshift_shift (p : Poly) : unshiftHom (shiftHom p) = p := by
  have h : unshiftHom.comp shiftHom = AlgHom.id K Poly := by
    apply MvPolynomial.algHom_ext; intro i; simp [shiftHom, unshiftHom]
  exact AlgHom.congr_fun h p

lemma eval_shift (p : Poly) (z : Fin 2 → K) :
    eval z (shiftHom p) = eval (fun i => z i - 1) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [shiftHom] at hp ⊢; rw [hp]; exact Or.inl rfl

lemma eval_shift_map (Q : MvPolynomial (Fin 2) ℚ) (x y : ℕ) :
    eval (pt x y) (shiftHom (map (algebraMap ℚ K) Q)) =
      algebraMap ℚ K (eval ![(x : ℚ), (y : ℚ)] Q) := by
  rw [eval_shift, eval_map]
  show _ = algebraMap ℚ K (eval₂ (RingHom.id ℚ) _ Q)
  rw [eval₂_comp_left]
  congr 1 with i
  fin_cases i <;> simp [pt]

/-- Normalize to lex-monic. -/
def mon (p : Poly) : Poly := p * C (MonomialOrder.lex.leadingCoeff p)⁻¹

lemma planeCurve_mon {p : Poly} (hp : Irreducible p) (h : (locus p).Nonempty) :
    PlaneCurve (mon p) := by
  let c := MonomialOrder.lex.leadingCoeff p
  have hc : c ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hp.ne_zero
  have hu : IsUnit c⁻¹ := isUnit_iff_ne_zero.mpr <| inv_ne_zero hc
  have ha := associated_mul_unit_right p _ (hu.map C)
  refine ⟨ha.irreducible hp, ?_, h.mono (locus_subset_of_dvd ha.dvd)⟩
  rw [mon, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C]
  exact mul_inv_cancel₀ hc

lemma eval_mon (p : Poly) (z : Fin 2 → K) (h : eval z p = 0) : eval z (mon p) = 0 := by
  simp [mon, h]

lemma eval_mon_eq_zero {p : Poly} (hp : p ≠ 0) (z : Fin 2 → K) :
    eval z (mon p) = 0 ↔ eval z p = 0 := by
  have hc : MonomialOrder.lex.leadingCoeff p ≠ 0 :=
    MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hp
  simp [mon, hc]

/-- **Reduction to finitely many exceptional curves.** -/
theorem reduce_to_curves (k ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) :
    ∃ ps : Finset Poly, (∀ p ∈ ps, ∃ s : Curve, s.poly = p ∧ Exceptional k ℓ s) ∧
      {q : ℕ × ℕ | q.1 ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
        ∀ p ∈ ps, eval (pt q.1 q.2) p ≠ 0}.Finite := by
  classical
  have := functionFieldTheory
  obtain ⟨Q, hQ, B, hB⟩ := surface_step k ℓ hℓ hk
  set Q' : Poly := shiftHom (map (algebraMap ℚ K) Q) with hQ'def
  have hQ' : Q' ≠ 0 := by
    intro h
    have h1 := unshift_shift (map (algebraMap ℚ K) Q)
    rw [← hQ'def, h, map_zero] at h1
    apply hQ
    apply map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    rw [← h1, map_zero]
  set fs := (UniqueFactorizationMonoid.factors Q').toFinset
  let good : Poly → Prop := fun p =>
    (locus p).Nonempty ∧ ∃ hc : PlaneCurve (mon p), Exceptional k ℓ ⟨mon p, hc⟩
  set ps := (fs.filter good).image mon
  refine ⟨ps, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨-, -, hc, hex⟩ := Finset.mem_filter.mp hp
    exact ⟨⟨mon p, hc⟩, rfl, hex⟩
  set N : ℕ := ⌈Real.exp B⌉₊
  let Sp : Poly → Set (ℕ × ℕ) := fun p => {q | q.1 ≤ q.2 ∧
    (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧ eval (pt q.1 q.2) p = 0 ∧
    ∀ p' ∈ ps, eval (pt q.1 q.2) p' ≠ 0}
  have hSp : ∀ p ∈ fs, (Sp p).Finite := by
    intro p hp
    have hpm : p ∈ UniqueFactorizationMonoid.factors Q' := Multiset.mem_toFinset.mp hp
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor p hpm
    by_cases hl : (locus p).Nonempty
    swap
    · convert Set.finite_empty
      ext ⟨x, y⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, h0, -⟩
      exact hl ⟨_, U_pt x y, h0⟩
    have hc := planeCurve_mon hirr hl
    set s : Curve := ⟨mon p, hc⟩
    by_cases hex : Exceptional k ℓ s
    · convert Set.finite_empty
      ext ⟨x, y⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, h0, hne⟩
      have hmem : mon p ∈ ps :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hl, hc, hex⟩, rfl⟩
      exact hne _ hmem (eval_mon p _ h0)
    · have H := not_not.mp hex
      refine (curve_finite k ℓ (by omega) (by omega) (uf s) (vf s) (adjoin_uv s) H).subset ?_
      rintro ⟨x, y⟩ ⟨hxy, hpf, h0, -⟩
      exact sol_of_locus s hxy hpf (eval_mon p _ h0)
  refine (((Set.finite_Iic N).prod (Set.finite_Iic N)).union
    (fs.finite_toSet.biUnion hSp)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hpf, hne⟩
  by_cases hQ0 : eval ![(x : ℚ), (y : ℚ)] Q ≠ 0
  · left
    have hlog := hB x y hxy hpf hQ0
    have hyN : y ≤ N := by
      have h1 : (y : ℝ) ≤ Real.exp B := by
        rcases Nat.eq_zero_or_pos y with h | h
        · rw [h]; simp; positivity
        · have hy : (0 : ℝ) < y := by exact_mod_cast h
          rw [← Real.exp_log hy]; exact Real.exp_le_exp.mpr hlog
      have := Nat.le_ceil (Real.exp B)
      exact_mod_cast h1.trans this
    exact ⟨Set.mem_Iic.mpr (hxy.trans hyN), Set.mem_Iic.mpr hyN⟩
  · right
    push Not at hQ0
    have hz : eval (pt x y) Q' = 0 := by rw [hQ'def, eval_shift_map, hQ0, map_zero]
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ'
    rw [← hu, map_mul] at hz
    have hu0 : eval (pt x y) (u : Poly) ≠ 0 := ((u.isUnit).map (eval (pt x y))).ne_zero
    have hprod := (mul_eq_zero.mp hz).resolve_right hu0
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
    obtain ⟨p, hpm, hp0⟩ := Multiset.mem_map.mp hprod
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hpm) ⟨hxy, hpf, hp0, hne⟩

end JSP773
