import JSP773.Interface

/-!
# JSP-000773 core, part 1: no affine relation in the one-pole situation

If `G = α F + β` in the one-pole situation, the matching condition forces the `G`-grid
`{(-j-β)/α}` into the `F`-grid `{-1,…,-k}`, so `1/α` is an integer; growth of the admissible pairs
forces `α = 1`, and then `y - x = β ≤ k - 1`, contradicting `x + k ≤ y`.
(Peilin, power separation §3.)
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

lemma eval_numPoly_zero_zero (k : ℕ) (p : K[X]) (τ : K) :
    (numPoly k 0 0 p).eval τ = ∏ i ∈ Finset.Icc 1 k, (p.eval τ + (i : K)) := by
  rw [eval_numPoly]; simp

lemma prod_shift_eq_zero_iff (k : ℕ) (z : K) :
    (∏ i ∈ Finset.Icc 1 k, (z + (i : K))) = 0 ↔ ∃ i ∈ Finset.Icc 1 k, z = -(i : K) := by
  rw [Finset.prod_eq_zero_iff]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · intro h; linear_combination h
  · intro h; rw [h]; ring

lemma exists_root_shift {F : K[X]} (hF : 1 ≤ F.natDegree) (z : K) : ∃ τ, F.eval τ = z := by
  have hdeg : (F - C z).degree ≠ 0 := by
    rw [degree_sub_C (by
      rw [degree_eq_natDegree (by rintro rfl; simp at hF)]; exact_mod_cast hF)]
    rw [degree_eq_natDegree (by rintro rfl; simp at hF)]
    exact_mod_cast (by omega : F.natDegree ≠ 0)
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨τ, by simpa [sub_eq_zero] using hτ⟩

lemma fiber_finite {F : K[X]} (hF : 1 ≤ F.natDegree) (z : K) : {τ | F.eval τ = z}.Finite := by
  have h0 : F - C z ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_C] at this
    simp at this; omega
  refine (Polynomial.finite_setOfPred_isRoot h0).subset ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  simp [IsRoot, hτ]

theorem OnePoleData.not_affine {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : OnePoleData k ℓ)
    (α β : K) (hG : D.G = C α * D.F + C β) : False := by
  have hF1 := D.degF_pos
  -- α ≠ 0
  have hα : α ≠ 0 := by
    rintro rfl
    have := D.deg_le
    rw [hG] at this
    simp at this; omega
  set P : K → K := fun z => ∏ i ∈ Finset.Icc 1 k, (z + (i : K)) with hPdef
  set Q : K → K := fun z => ∏ j ∈ Finset.Icc 1 ℓ, (α * z + β + (j : K)) with hQdef
  have hPev : ∀ τ, (numPoly k 0 0 D.F).eval τ = P (D.F.eval τ) := fun τ => eval_numPoly_zero_zero k _ τ
  have hQev : ∀ τ, (numPoly ℓ 0 0 D.G).eval τ = Q (D.F.eval τ) := by
    intro τ
    rw [eval_numPoly_zero_zero, hG]
    simp [Q]
  -- the set of bad levels
  set S : Set K := {z | (P z = 0 ∧ Q z ≠ 0) ∨ (P z ≠ 0 ∧ Q z = 0)}
  choose τ hτ using exists_root_shift hF1
  have hmaps : Set.MapsTo τ S (xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G)) := by
    intro z hz
    simp only [xorZeros, Set.mem_ofPred_eq, hPev, hQev, hτ]
    exact hz
  have hinj : Set.InjOn τ S := by
    intro z _ z' _ e
    rw [← hτ z, ← hτ z', e]
  obtain ⟨hXf, hX1⟩ := D.matching
  have hS1 : S.ncard ≤ 1 := (Set.ncard_le_ncard_of_injOn τ hmaps hinj hXf).trans hX1
  have hSf : S.Finite := Set.Finite.of_finite_image (hXf.subset hmaps.image_subset) hinj
  -- zeros of Q
  set R : Set K := (fun j : ℕ => (-(j : K) - β) / α) '' (Finset.Icc 1 ℓ : Set ℕ)
  have hRcard : R.ncard ≤ ℓ := by
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hRf : R.Finite := (Finset.finite_toSet _).image _
  have hQR : ∀ z, Q z = 0 → z ∈ R := by
    intro z hz
    obtain ⟨j, hj, h0⟩ := Finset.prod_eq_zero_iff.mp hz
    refine ⟨j, by simpa using hj, ?_⟩
    field_simp
    linear_combination -h0
  have hQz : ∀ j ∈ Finset.Icc 1 ℓ, Q ((-(j : K) - β) / α) = 0 := by
    intro j hj
    refine Finset.prod_eq_zero hj ?_
    field_simp
    ring
  -- every zero of Q is a zero of P
  have hgrid : ∀ j ∈ Finset.Icc 1 ℓ, P ((-(j : K) - β) / α) = 0 := by
    intro j hj
    set z := (-(j : K) - β) / α
    by_contra hPz
    have hzS : z ∈ S := Or.inr ⟨hPz, hQz j hj⟩
    -- then every `-i` is a zero of `Q`
    have hall : ∀ i ∈ Finset.Icc 1 k, -(i : K) ∈ R := by
      intro i hi
      have hP0 : P (-(i : K)) = 0 := Finset.prod_eq_zero hi (by ring)
      by_contra hR
      have hQ0 : Q (-(i : K)) ≠ 0 := fun h => hR (hQR _ h)
      have hiS : -(i : K) ∈ S := Or.inl ⟨hP0, hQ0⟩
      have hne : -(i : K) ≠ z := by
        intro e; rw [e] at hP0; exact hPz hP0
      have := Set.two_lt_ncard_iff hSf
      have h2 : 2 ≤ S.ncard := by
        rw [← Set.ncard_pair hne]
        exact Set.ncard_le_ncard (by
          intro w hw
          rcases hw with rfl | rfl
          · exact hiS
          · exact hzS) hSf
      omega
    have hsub : insert z ((fun i : ℕ => -(i : K)) '' (Finset.Icc 1 k : Set ℕ)) ⊆ R := by
      rintro w (rfl | ⟨i, hi, rfl⟩)
      · exact hQR _ (hQz j hj)
      · exact hall i (by simpa using hi)
    have hznot : z ∉ (fun i : ℕ => -(i : K)) '' (Finset.Icc 1 k : Set ℕ) := by
      rintro ⟨i, hi, e⟩
      apply hPz
      rw [← e]
      exact Finset.prod_eq_zero (by simpa using hi) (by ring)
    have hinjneg : Set.InjOn (fun i : ℕ => -(i : K)) (Finset.Icc 1 k : Set ℕ) := by
      intro a _ b _ e
      simpa using e
    have hcard := Set.ncard_le_ncard hsub hRf
    rw [Set.ncard_insert_of_notMem hznot ((Finset.finite_toSet _).image _),
      hinjneg.ncard_image, Set.ncard_coe_finset, Nat.card_Icc] at hcard
    omega
  -- the two grid points j = 1, 2
  obtain ⟨i₁, hi₁, e₁⟩ := (prod_shift_eq_zero_iff k _).mp (hgrid 1 (by simp; omega))
  obtain ⟨i₂, hi₂, e₂⟩ := (prod_shift_eq_zero_iff k _).mp (hgrid 2 (by simp; omega))
  have hd : 1 / α = ((i₂ : ℤ) - i₁ : ℤ) := by
    push_cast
    have : (-(1 : ℕ) - β) / α - (-((2 : ℕ) : K) - β) / α = 1 / α := by
      field_simp; push_cast; ring
    rw [← this, e₁, e₂]; ring
  set d : ℤ := (i₂ : ℤ) - i₁
  have hαd : α * (d : K) = 1 := by rw [← hd]; field_simp
  have h1 : α * (i₁ : K) = 1 + β := by
    have := e₁
    rw [div_eq_iff hα] at this
    push_cast at this
    linear_combination this
  -- one admissible parameter value suffices
  obtain ⟨τ₀, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  have hyx : (y : K) = α * x + β := by
    rw [← hy, ← hx, hG]; simp
  have key : (d * ((y : ℤ) + 1) : ℤ) = (x : ℤ) + i₁ := by
    apply Int.cast_injective (α := K)
    push_cast
    linear_combination (d : K) * hyx - (d : K) * h1 + ((x : K) + i₁) * hαd
  have hi₁ := Finset.mem_Icc.mp hi₁
  rcases lt_trichotomy d 1 with hd1 | hd1 | hd1
  · have : d * ((y : ℤ) + 1) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  · rw [hd1] at key; omega
  · have : 2 * ((y : ℤ) + 1) ≤ d * ((y : ℤ) + 1) := by
      apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

end JSP773
