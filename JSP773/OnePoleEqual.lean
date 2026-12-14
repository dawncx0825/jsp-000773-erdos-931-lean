/-
The one-pole situation with equal degrees is impossible: power separation §2 gives an affine relation,
which `AffineExclusion` rules out.
-/
import JSP773.AffineExclusion
import JSP773.Weights
import JSP773.Growth

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

/-- The complex embedding of `K` as a ring hom. -/
def cxHom : K →+* ℂ := ((OAI.NumberTheory.Transcendence.qbar).val.comp toQbar.toAlgHom).toRingHom

lemma numPoly_zero_iff (n : ℕ) (P : K[X]) (τ : K) :
    (numPoly n 0 0 P).eval τ = 0 ↔ Fibre.inG n (-(P.eval τ) - 1) := by
  rw [eval_numPoly, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h0⟩
    rw [Finset.mem_Icc] at hi
    refine ⟨i - 1, by omega, ?_⟩
    simp only [pow_zero, mul_one] at h0
    rw [Nat.cast_sub hi.1]; push_cast; linear_combination -h0
  · rintro ⟨j, hj, hz⟩
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [pow_zero, mul_one]; push_cast; linear_combination -hz

theorem OnePoleData.not_equal_degree {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : OnePoleData k ℓ)
    (h : D.F.natDegree = D.G.natDegree) : False := by
  classical
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := h ▸ hF
  set f : K[X] := -(D.F + C 1) with hf
  set g : K[X] := -(D.G + C 1) with hg
  have hnd : ∀ P : K[X], (-(P + C 1)).natDegree = P.natDegree := fun P => by
    rw [natDegree_neg, natDegree_add_C]
  have hlc : ∀ P : K[X], 1 ≤ P.natDegree → (-(P + C 1)).leadingCoeff = -P.leadingCoeff :=
    fun P hP => by
      rw [leadingCoeff_neg, leadingCoeff_add_of_degree_lt'
        (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))]
  have hev : ∀ (P : K[X]) (τ : K), (-(P + C 1)).eval τ = -(P.eval τ) - 1 := fun P τ => by
    simp; ring
  have hf1 : 1 ≤ f.natDegree := by rw [hf, hnd]; exact hF
  have hdeg : g.natDegree = f.natDegree := by rw [hf, hg, hnd, hnd, h]
  have ha : ∀ q : ℚ, (q : K) * f.leadingCoeff = g.leadingCoeff → 1 ≤ q := by
    intro q hq
    rw [hf, hg, hlc _ hF, hlc _ hG] at hq
    refine Growth.ratio_ge_one cxHom hF h.symm (by linear_combination -hq) ?_
    refine D.infinite.mono ?_
    rintro τ ⟨x, y, hx, hy, hxy, -⟩
    exact ⟨x, y, hx, hy, by omega⟩
  have hM : ∀ t₁ t₂, Fibre.Bad k ℓ f g t₁ → Fibre.Bad k ℓ f g t₂ → t₁ = t₂ := by
    have hmem : ∀ t, Fibre.Bad k ℓ f g t →
        t ∈ xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G) := by
      intro t ht
      simp only [xorZeros, Set.mem_ofPred_eq, ne_eq, numPoly_zero_iff]
      simp only [Fibre.Bad, hf, hg, hev] at ht
      tauto
    intro t₁ t₂ h₁ h₂
    exact (Set.ncard_le_one D.matching.1).mp D.matching.2 _ (hmem _ h₁) _ (hmem _ h₂)
  obtain ⟨α, β, hab⟩ := Fibre.equal_degree_affine hℓ hk hf1 hdeg ha hM
  refine D.not_affine hℓ hk α (α - β - 1) ?_
  have : D.G = -g - C 1 := by rw [hg]; ring
  rw [this, hab, hf, C_sub, C_sub, C_1]
  ring

end JSP773
