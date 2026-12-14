import Mathlib

/-!
# Appendix D §4.3: linear algebra for the structured rank test

Over a field `F`, a bilinear form `Λ` on `F^n × F^m` (a matrix) is killed by three families of
columns `(x, y)` (meaning `xᵀ Λ y = 0`), after a change of basis `Φ` on the first factor and `Ψ` on
the second:

* a lower-triangular family indexed by a down-closed set of cells,
* an upper-triangular family indexed by an up-closed set of cells,
* a family whose projection onto the remaining cells is square-invertible.

Then `Λ = 0`. A matrix whose left kernel is trivial over a field is onto, and an integer matrix that
is onto mod `P` is onto over any char-0 field.
-/

namespace JSP773.DRank43

open Finset Matrix

section tri

variable {F : Type*} [Field F] {n m : ℕ}

/-- Lower-triangular elimination on a down-closed set of cells. -/
theorem kill_lower (M : Fin n → Fin m → F) (ξ : Fin n → Fin n → F) (η : Fin m → Fin m → F)
    (hξ : ∀ α α', α < α' → ξ α α' = 0) (hξd : ∀ α, ξ α α ≠ 0)
    (hη : ∀ β β', β < β' → η β β' = 0) (hηd : ∀ β, η β β ≠ 0)
    (D : Fin n → Fin m → Prop) (hD : ∀ α β α' β', D α β → α' ≤ α → β' ≤ β → D α' β')
    (h : ∀ α β, D α β → ∑ α', ∑ β', ξ α α' * M α' β' * η β β' = 0) :
    ∀ α β, D α β → M α β = 0 := by
  suffices H : ∀ N, ∀ (α : Fin n) (β : Fin m), (α : ℕ) + (β : ℕ) = N → D α β → M α β = 0 from
    fun α β => H _ α β rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro α β hN hαβ
  have key := h α β hαβ
  rw [sum_eq_single α, sum_eq_single β] at key
  · rcases mul_eq_zero.mp key with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (hξd α)
      · exact h2
    · exact absurd h1 (hηd β)
  · intro β' _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [ih (α + β') (by rw [← hN]; exact Nat.add_lt_add_left hlt _) α β' rfl
        (hD α β α β' hαβ le_rfl hlt.le)]; simp
    · rw [hη β β' hlt]; simp
  · intro h; exact absurd (mem_univ _) h
  · intro α' _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine sum_eq_zero fun β' _ => ?_
      rcases le_or_gt β' β with hb | hb
      · rw [ih (α' + β') (by rw [← hN]; exact Nat.add_lt_add_of_lt_of_le hlt hb) α' β' rfl
          (hD α β α' β' hαβ hlt.le hb)]; simp
      · rw [hη β β' hb]; simp
    · refine sum_eq_zero fun β' _ => ?_
      rw [hξ α α' hlt]; simp
  · intro h; exact absurd (mem_univ _) h

/-- Upper-triangular elimination on an up-closed set of cells (reverse both orders). -/
theorem kill_upper (M : Fin n → Fin m → F) (ξ : Fin n → Fin n → F) (η : Fin m → Fin m → F)
    (hξ : ∀ α α', α' < α → ξ α α' = 0) (hξd : ∀ α, ξ α α ≠ 0)
    (hη : ∀ β β', β' < β → η β β' = 0) (hηd : ∀ β, η β β ≠ 0)
    (U : Fin n → Fin m → Prop) (hU : ∀ α β α' β', U α β → α ≤ α' → β ≤ β' → U α' β')
    (h : ∀ α β, U α β → ∑ α', ∑ β', ξ α α' * M α' β' * η β β' = 0) :
    ∀ α β, U α β → M α β = 0 := by
  have key := kill_lower (fun α β => M α.rev β.rev) (fun α α' => ξ α.rev α'.rev)
    (fun β β' => η β.rev β'.rev)
    (fun α α' hlt => hξ _ _ (Fin.rev_lt_rev.mpr hlt)) (fun α => hξd _)
    (fun β β' hlt => hη _ _ (Fin.rev_lt_rev.mpr hlt)) (fun β => hηd _)
    (fun α β => U α.rev β.rev)
    (fun α β α' β' hU' ha hb => hU _ _ _ _ hU' (Fin.rev_le_rev.mpr ha) (Fin.rev_le_rev.mpr hb))
    (fun α β hU' => by
      have e := h α.rev β.rev hU'
      rw [← e]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun α' => ?_
      exact Fintype.sum_equiv Fin.revPerm _ _ fun β' => by simp)
  intro α β hαβ
  simpa using key α.rev β.rev (by simpa using hαβ)

/-- Square-invertible projection onto the remaining cells. -/
theorem kill_proj {nc ng : ℕ} (M : Fin n → Fin m → F) (cell : Fin nc → Fin n × Fin m)
    (hcell : Function.Injective cell)
    (hout : ∀ α β, (∀ c, cell c ≠ (α, β)) → M α β = 0)
    (ξ : Fin ng → Fin n → F) (η : Fin ng → Fin m → F)
    (h : ∀ g, ∑ α, ∑ β, ξ g α * M α β * η g β = 0)
    (R : Matrix (Fin ng) (Fin nc) F)
    (hR : (Matrix.of fun c g => ξ g (cell c).1 * η g (cell c).2) * R = 1) :
    ∀ c, M (cell c).1 (cell c).2 = 0 := by
  set μ : Fin nc → F := fun c => M (cell c).1 (cell c).2
  set Q : Matrix (Fin nc) (Fin ng) F := Matrix.of fun c g => ξ g (cell c).1 * η g (cell c).2
  have hQ : μ ᵥ* Q = 0 := by
    funext g
    have e := h g
    rw [← Fintype.sum_prod_type'] at e
    have e2 : ∑ x : Fin n × Fin m, ξ g x.1 * M x.1 x.2 * η g x.2 =
        ∑ x ∈ univ.image cell, ξ g x.1 * M x.1 x.2 * η g x.2 := by
      refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
      have : M x.1 x.2 = 0 := hout x.1 x.2 fun c hc => hx (mem_image.mpr ⟨c, mem_univ _, by rw [hc]⟩)
      rw [this]; simp
    rw [e2, sum_image fun a _ b _ hab => hcell hab] at e
    simp only [vecMul, dotProduct, Pi.zero_apply, μ, Q, of_apply]
    rw [← e]; refine sum_congr rfl fun c _ => by ring
  have : μ = 0 := by
    calc μ = μ ᵥ* (Q * R) := by rw [hR, vecMul_one]
      _ = 0 := by rw [← vecMul_vecMul, hQ, zero_vecMul]
  intro c
  exact congrFun this c

end tri

section kernel

variable {F : Type*} [Field F] {n m : ℕ}

/-- The pairing `xᵀ Λ y` in new coordinates `Φ x`, `Ψ y`, with `M = Φ'ᵀ Λ Ψ'`. -/
lemma bil_change (Λ : Matrix (Fin n) (Fin m) F) (Φ Φ' : Matrix (Fin n) (Fin n) F)
    (Ψ Ψ' : Matrix (Fin m) (Fin m) F) (hΦ : Φ' * Φ = 1) (hΨ : Ψ' * Ψ = 1)
    (x : Fin n → F) (y : Fin m → F) :
    ∑ α, ∑ β, (Φ *ᵥ x) α * (Φ'ᵀ * Λ * Ψ') α β * (Ψ *ᵥ y) β = x ⬝ᵥ (Λ *ᵥ y) := by
  have e1 : ∑ α, ∑ β, (Φ *ᵥ x) α * (Φ'ᵀ * Λ * Ψ') α β * (Ψ *ᵥ y) β =
      (Φ *ᵥ x) ⬝ᵥ ((Φ'ᵀ * Λ * Ψ') *ᵥ (Ψ *ᵥ y)) := by
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring_nf
  have hT : Φᵀ * Φ'ᵀ = 1 := by rw [← transpose_mul, hΦ, transpose_one]
  have hL : Φᵀ * (Φ'ᵀ * Λ * Ψ') * Ψ = Λ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hΨ, Matrix.mul_one, ← Matrix.mul_assoc, hT,
      Matrix.one_mul]
  rw [e1, mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    mulVec_mulVec, ← Matrix.mul_assoc, hL]

lemma dotProduct_mulVec_eq (Λ : Matrix (Fin n) (Fin m) F) (x : Fin n → F) (y : Fin m → F) :
    x ⬝ᵥ (Λ *ᵥ y) = ∑ α, ∑ β, x α * Λ α β * y β := by
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring

/-- From `M = Φ'ᵀ Λ Ψ' = 0` back to `Λ = 0`. -/
lemma eq_zero_of_change_eq_zero (Λ : Matrix (Fin n) (Fin m) F) (Φ Φ' : Matrix (Fin n) (Fin n) F)
    (Ψ Ψ' : Matrix (Fin m) (Fin m) F) (hΦ : Φ' * Φ = 1) (hΨ : Ψ' * Ψ = 1)
    (h0 : ∀ α β, (Φ'ᵀ * Λ * Ψ') α β = 0) : Λ = 0 := by
  have hT : Φᵀ * Φ'ᵀ = 1 := by rw [← transpose_mul, hΦ, transpose_one]
  have hz : (Φ'ᵀ * Λ * Ψ' : Matrix (Fin n) (Fin m) F) = 0 := by ext α β; exact h0 α β
  have hL : Φᵀ * (Φ'ᵀ * Λ * Ψ') * Ψ = Λ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hΨ, Matrix.mul_one, ← Matrix.mul_assoc, hT,
      Matrix.one_mul]
  rw [← hL, hz, Matrix.mul_zero, Matrix.zero_mul]

end kernel

section onto

/-- Trivial left kernel over a field gives an onto `mulVec`. -/
theorem mulVec_surjective_of_vecMul_injective {K : Type*} [Field K] {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq r] [DecidableEq c] (A : Matrix r c K)
    (h : ∀ v : r → K, v ᵥ* A = 0 → v = 0) : Function.Surjective A.mulVec := by
  have hinj : Function.Injective Aᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply h
    rw [← mulVec_transpose]; exact hv
  have hrk : Aᵀ.rank = Fintype.card r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  rw [rank_transpose] at hrk
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hrk, Module.finrank_fintype_fun_eq_card]
  intro b
  have : b ∈ LinearMap.range A.mulVecLin := htop ▸ Submodule.mem_top
  obtain ⟨x, hx⟩ := this
  exact ⟨x, hx⟩

/-- An integer matrix that is onto mod `P` (a prime, so `ZMod P` is a field) is onto over any
char-0 field. -/
theorem onto_of_onto_mod {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] [DecidableEq c] {P : ℕ} [Fact (1 < P)] (A : Matrix r c ℤ)
    (h : Function.Surjective (A.map (Int.cast : ℤ → ZMod P)).mulVec) (b : r → 𝕜) :
    ∃ x : c → 𝕜, (A.map (Int.cast : ℤ → 𝕜)).mulVec x = b := by
  choose N hN using fun i : r => h (Pi.single i 1)
  let NZ : Matrix c r ℤ := fun k j => ((N j k).val : ℤ)
  have hN' : NZ.map (Int.cast : ℤ → ZMod P) = fun k j => N j k := by
    ext k j
    show ((((N j k).val : ℤ)) : ZMod P) = N j k
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hMN : (Int.castRingHom (ZMod P)).mapMatrix (A * NZ) = 1 := by
    rw [RingHom.mapMatrix_apply, Matrix.map_mul]
    change A.map (Int.cast : ℤ → ZMod P) * NZ.map (Int.cast : ℤ → ZMod P) = 1
    rw [hN']
    ext i j
    have e := congrFun (hN j) i
    rw [one_apply, ← Pi.single_apply, ← e]
    simp only [mul_apply, mulVec, dotProduct]
    rfl
  have hdet : (A * NZ).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_one, ← RingHom.map_det, h0, map_zero] at h1
    exact zero_ne_one h1
  set G := (Int.castRingHom 𝕜).mapMatrix (A * NZ)
  have hG : IsUnit G.det := by
    rw [isUnit_iff_ne_zero, ← RingHom.map_det]
    simpa using hdet
  refine ⟨(NZ.map (Int.cast : ℤ → 𝕜)).mulVec (G⁻¹.mulVec b), ?_⟩
  rw [mulVec_mulVec, mulVec_mulVec]
  have hMN' : A.map (Int.cast : ℤ → 𝕜) * NZ.map (Int.cast : ℤ → 𝕜) = G := by
    simp only [G, RingHom.mapMatrix_apply]
    rw [Matrix.map_mul]; rfl
  rw [hMN', mul_nonsing_inv _ hG, one_mulVec]

end onto

end JSP773.DRank43
