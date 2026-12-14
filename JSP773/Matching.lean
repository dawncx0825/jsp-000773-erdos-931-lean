import JSP773.Param

/-!
# Stage 3c-2 of JSP-000773: the matching condition in polynomial form

With `pf(t) = f·(t-a)^m`, `pg(t) = g·(t-a)^m`, put
`PA = ∏_{i=1}^k (pf + i (X-a)^m)` and `PB = ∏_{j=1}^ℓ (pg + j (X-a)^m)`.
A parameter value where exactly one of `PA, PB` vanishes is a marked place that is not a common
zero. On an exceptional curve there is at most one such value in the one-pole case, and none other
than `a` in the two-pole case.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
open Polynomial

/-- `∏_{i=1}^k (p + i (X-a)^m)`. -/
def numPoly (k : ℕ) (a : K) (m : ℕ) (p : K[X]) : K[X] :=
  ∏ i ∈ Finset.Icc 1 k, (p + C (i : K) * (X - C a) ^ m)

lemma eval_numPoly (k : ℕ) (a : K) (m : ℕ) (p : K[X]) (τ : K) :
    (numPoly k a m p).eval τ = ∏ i ∈ Finset.Icc 1 k, (p.eval τ + (i : K) * (τ - a) ^ m) := by
  simp [numPoly, eval_prod]

/-- Parameter values where exactly one of the two blocks vanishes. -/
def badSet (k ℓ : ℕ) (a : K) (m : ℕ) (pf pg : K[X]) : Set K :=
  {τ | ((numPoly k a m pf).eval τ = 0 ∧ (numPoly ℓ a m pg).eval τ ≠ 0) ∨
    ((numPoly k a m pf).eval τ ≠ 0 ∧ (numPoly ℓ a m pg).eval τ = 0)}

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

lemma exists_place_res [PlaceTheory] {t : F} (ht : Nonconstant t) (τ : K) :
    ∃ P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F, P.Reg t ∧ P.res t = τ := by
  obtain ⟨P, hP⟩ := exists_extends (Polynomial.aeval t)
    ((transcendental_iff_injective).mp ht.transcendental) (Polynomial.aeval τ)
  exact ⟨P, by simpa using (hP X).1, by simpa using (hP X).2⟩

lemma block_mul_pow (k : ℕ) {f t : F} {a : K} {m : ℕ} {p : K[X]}
    (hp : Polynomial.aeval t p = f * (t - algebraMap K F a) ^ m) :
    (∏ i ∈ Finset.Icc 1 k, (f + algebraMap K F (i : K))) * (t - algebraMap K F a) ^ (m * k) =
      Polynomial.aeval t (numPoly k a m p) := by
  have hk : (t - algebraMap K F a) ^ (m * k) =
      ∏ _i ∈ Finset.Icc 1 k, (t - algebraMap K F a) ^ m := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
  rw [hk, ← Finset.prod_mul_distrib, numPoly, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, hp]
  ring

/-- At a place where `f, g, t` are regular and `t - a` is a unit (or `m = 0`), a bad parameter value
gives a marked place which is not a common zero. -/
lemma place_mem_of_bad [PlaceTheory] (k ℓ : ℕ) {f g t : F} {a : K} {m : ℕ} {pf pg : K[X]}
    (hpf : Polynomial.aeval t pf = f * (t - algebraMap K F a) ^ m)
    (hpg : Polynomial.aeval t pg = g * (t - algebraMap K F a) ^ m)
    (hA : numPoly k a m pf ≠ 0) (hB : numPoly ℓ a m pg ≠ 0) (ht : Nonconstant t)
    {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} (hf : P.Reg f) (hg : P.Reg g)
    (htr : P.Reg t) (hu : m = 0 ∨ P.res t ≠ a) (hbad : P.res t ∈ badSet k ℓ a m pf pg) :
    P ∈ OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g) \
      czSet (blockFn k f g 0) (blockFn ℓ f g 1) := by
  have hinj := (transcendental_iff_injective (R := K) (x := t)).mp ht.transcendental
  set u := t - algebraMap K F a
  have hur : P.Reg u := P.reg_sub htr (P.reg_algebraMap a)
  have hres_u : P.res u = P.res t - a := by
    rw [P.res_sub htr (P.reg_algebraMap a), P.res_algebraMap]
  have hpow : ∀ n, P.res u ^ (m * n) ≠ 0 := by
    intro n
    rcases hu with h | h
    · simp [h]
    · exact pow_ne_zero _ (by rw [hres_u]; exact sub_ne_zero.mpr h)
  -- the two blocks as elements of F
  have hAeq := block_mul_pow k hpf
  have hBeq := block_mul_pow ℓ hpg
  rw [← blockFn_zero (g := g)] at hAeq
  rw [← blockFn_one (f := f)] at hBeq
  have hAr : P.Reg (blockFn k f g 0) := by
    rw [blockFn_zero]; exact P.mem_O.mp (Subalgebra.prod_mem _ fun i _ => P.mem_O.mpr (P.reg_add hf (P.reg_algebraMap _)))
  have hBr : P.Reg (blockFn ℓ f g 1) := by
    rw [blockFn_one]; exact P.mem_O.mp (Subalgebra.prod_mem _ fun i _ => P.mem_O.mpr (P.reg_add hg (P.reg_algebraMap _)))
  set A := blockFn k f g 0
  set B := blockFn ℓ f g 1
  have hA0 : A ≠ 0 := by
    intro h
    apply hA
    apply hinj
    rw [map_zero, ← hAeq, h, zero_mul]
  have hB0 : B ≠ 0 := by
    intro h
    apply hB
    apply hinj
    rw [map_zero, ← hBeq, h, zero_mul]
  -- residues
  have key : ∀ (z : F) (n : ℕ) (q : K[X]), P.Reg z → z ≠ 0 →
      z * u ^ (m * n) = Polynomial.aeval t q → (0 < P.ord z ↔ q.eval (P.res t) = 0) := by
    intro z n q hz hz0 hq
    have h1 : P.res (z * u ^ (m * n)) = q.eval (P.res t) := by rw [hq, P.res_aeval htr]
    rw [P.res_mul hz (P.reg_pow hur _), P.res_pow] at h1
    rw [← P.van_iff hz0, ← P.res_eq_zero_iff hz, ← h1]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right (hpow n)
  have kA := key A _ _ hAr hA0 hAeq
  have kB := key B _ _ hBr hB0 hBeq
  have hAnn : 0 ≤ P.ord A := hAr
  have hBnn : 0 ≤ P.ord B := hBr
  refine ⟨⟨3, 0, ?_⟩, ?_⟩
  · rw [tup_three, tup_zero, P.ord_mul hA0 hB0, P.ord_one]
    rcases hbad with ⟨h1, -⟩ | ⟨-, h2⟩
    · have := kA.mpr h1; omega
    · have := kB.mpr h2; omega
  · rintro ⟨h1, h2⟩
    rcases hbad with ⟨-, h⟩ | ⟨h, -⟩
    · exact h (kB.mp h2)
    · exact h (kA.mp h1)

/-- **Stage 3c-2.** The matching condition on an exceptional curve, in polynomial form. -/
theorem exceptional_badSet (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (s : Curve)
    (h : Exceptional k ℓ s) (O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) (t : s.Fn)
    (ht : Leading O₂ 1 t) (a : K) (m : ℕ) (pf pg : K[X])
    (hpf : Polynomial.aeval t pf = uf s * (t - algebraMap K s.Fn a) ^ m)
    (hpg : Polynomial.aeval t pg = vf s * (t - algebraMap K s.Fn a) ^ m)
    (hcase : (poleSet (uf s) (vf s) = {O₂} ∧ m = 0) ∨
      ∃ O₁, O₁ ≠ O₂ ∧ poleSet (uf s) (vf s) = {O₁, O₂} ∧ O₁.res t = a)
    (hA : numPoly k a m pf ≠ 0) (hB : numPoly ℓ a m pg ≠ 0) :
    (m = 0 ∧ (badSet k ℓ a m pf pg).Finite ∧ (badSet k ℓ a m pf pg).ncard ≤ 1) ∨
      badSet k ℓ a m pf pg ⊆ {a} := by
  have := functionFieldTheory
  obtain ⟨-, hcard, hsub, -⟩ := exceptional_curve_shape k ℓ hk hl s h
  set M := OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s))
  set Cz := czSet (blockFn k (uf s) (vf s) 0) (blockFn ℓ (uf s) (vf s) 1)
  set S := poleSet (uf s) (vf s)
  have hMf : M.Finite := marks_finite _
  have hMCf : (M \ Cz).Finite := hMf.sdiff
  set D := (M \ Cz) \ S
  have hDf : D.Finite := hMCf.sdiff
  have hD : D.ncard + S.ncard ≤ 2 := by
    have e : D.ncard = (M \ Cz).ncard - S.ncard := Set.ncard_sdiff hsub (hMCf.subset hsub)
    have := Set.ncard_le_ncard hsub hMCf
    omega
  have hnc : Nonconstant t := ht.nonconstant one_pos
  choose Pτ hPreg hPres using exists_place_res hnc
  have hne2 : ∀ τ, Pτ τ ≠ O₂ := by
    intro τ e
    have h1 := hPreg τ
    rw [e] at h1
    have := ht.ord
    exact absurd h1 (by unfold OAI.NumberTheory.Vojta.Unbounded.Four.Place.Reg; omega)
  have regS : ∀ P, P ∉ S → P.Reg (uf s) ∧ P.Reg (vf s) := by
    intro P hP
    simp only [S, poleSet, Set.mem_ofPred_eq, not_or, not_lt] at hP
    exact hP
  have hinj : Set.InjOn Pτ (badSet k ℓ a m pf pg) := by
    intro τ _ τ' _ e
    rw [← hPres τ, ← hPres τ', e]
  rcases hcase with ⟨hS, hm⟩ | ⟨O₁, h12, hS, hO₁⟩
  · left
    have hmaps : Set.MapsTo Pτ (badSet k ℓ a m pf pg) D := by
      intro τ hτ
      have hnS : Pτ τ ∉ S := by rw [hS]; exact hne2 τ
      obtain ⟨hf, hg⟩ := regS _ hnS
      exact ⟨place_mem_of_bad k ℓ hpf hpg hA hB hnc hf hg (hPreg τ) (Or.inl hm)
        (by rw [hPres τ]; exact hτ), hnS⟩
    have hS1 : S.ncard = 1 := by rw [hS, Set.ncard_singleton]
    refine ⟨hm, Set.Finite.of_finite_image (hDf.subset (hmaps.image_subset)) hinj, ?_⟩
    have := Set.ncard_le_ncard_of_injOn Pτ hmaps hinj hDf
    omega
  · right
    intro τ hτ
    by_contra hτa
    rw [Set.mem_singleton_iff] at hτa
    have hnS : Pτ τ ∉ S := by
      rw [hS]
      rintro (e | e)
      · apply hτa
        rw [← hPres τ, e, hO₁]
      · exact hne2 τ e
    obtain ⟨hf, hg⟩ := regS _ hnS
    have hmem : Pτ τ ∈ D := ⟨place_mem_of_bad k ℓ hpf hpg hA hB hnc hf hg (hPreg τ)
      (Or.inr (by rw [hPres τ]; exact hτa)) (by rw [hPres τ]; exact hτ), hnS⟩
    have hS2 : S.ncard = 2 := by rw [hS, Set.ncard_pair h12]
    have hpos : 0 < D.ncard := (Set.ncard_pos hDf).mpr ⟨_, hmem⟩
    omega

end JSP773
