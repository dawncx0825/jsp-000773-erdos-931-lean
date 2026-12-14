import JSP773.DLocal

/-!
# Appendix D §1, two-pole (Laurent) case: the padded numerator

In the Laurent configuration `f = F / X^m`, `g = G / X^n` the cleared numerator of Peilin's
differential (2) is not `Φ = ∑ f^a g^b hom_w(R_{ab})(α, β)` but its *padded* form

`Φ♭ = ∑_{a<A} ∑_{b<B} (f₀^a f₁^{A-a}) (g₀^b g₁^{B-b}) hom_w(R_{ab})(α, β)`,

where `f = f₀ / f₁`, `g = g₀ / g₁` (so `f₁ = X^m`, `g₁ = X^n`). Multiplying the `(a, b)` term by
`f₁^{A-a} g₁^{B-b}` clears the denominators uniformly, which is what makes `Φ♭` a polynomial.

The three lemmas here are the padded analogues of `pow_expand`, `Phi_expand` and `local_dvd` in
`DLocal`: the Taylor shift at a common mark is *literally the same* `shift R t₁ t₂ A B a' b'`, since
the padding factors do not depend on `a`, `b` through the base point.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- Padded cleared numerator `Φ♭ = ∑ f₀^a f₁^{A-a} g₀^b g₁^{B-b} hom_w(R_{ab})(α, β)`. -/
def PhiH (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X]) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ b ∈ range B,
    (f₀ ^ a * f₁ ^ (A - a)) * (g₀ ^ b * g₁ ^ (B - b)) * hom w (R a b) α β

/-- Padded binomial expansion: `(u + t f₁)^a f₁^{A-a} = ∑_{a'} C(a, a') t^{a-a'} u^{a'} f₁^{A-a'}`. -/
lemma pow_expandH (u f₁ : 𝕜[X]) (t : 𝕜) {a A : ℕ} (ha : a < A) :
    (u + C t * f₁) ^ a * f₁ ^ (A - a)
      = ∑ a' ∈ range A, C ((a.choose a' : 𝕜) * t ^ (a - a')) * (u ^ a' * f₁ ^ (A - a')) := by
  rw [add_pow, Finset.sum_mul,
    Finset.sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ A))]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rcases Nat.lt_or_ge a i with hia | hia
    · simp [Nat.choose_eq_zero_of_lt hia]
    · have h : f₁ ^ (A - i) = f₁ ^ (a - i) * f₁ ^ (A - a) := by
        rw [← pow_add]; congr 1; omega
      rw [mul_pow, h]
      simp only [map_mul, map_pow, map_natCast]
      ring
  · intro i _ hi
    have : a < i := by simpa using hi
    simp [Nat.choose_eq_zero_of_lt this]

lemma PhiH_expand (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (u v f₁ g₁ : 𝕜[X]) (t₁ t₂ : 𝕜) (α β : 𝕜[X]) :
    PhiH R A B w (u + C t₁ * f₁) f₁ (v + C t₂ * g₁) g₁ α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, (u ^ a' * f₁ ^ (A - a')) * (v ^ b' * g₁ ^ (B - b')) *
        hom w (shift R t₁ t₂ A B a' b') α β := by
  unfold PhiH shift
  simp only [hom_finsum, hom_C_mul, Finset.mul_sum]
  have e1 : ∀ a ∈ range A, ∀ b ∈ range B,
      ((u + C t₁ * f₁) ^ a * f₁ ^ (A - a)) * ((v + C t₂ * g₁) ^ b * g₁ ^ (B - b)) *
          hom w (R a b) α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, (u ^ a' * f₁ ^ (A - a')) * (v ^ b' * g₁ ^ (B - b')) *
        (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
          hom w (R a b) α β) := by
    intro a ha b hb
    rw [pow_expandH u f₁ t₁ (mem_range.mp ha), pow_expandH v g₁ t₂ (mem_range.mp hb),
      sum_mul, sum_mul]
    refine sum_congr rfl fun a' _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun b' _ => ?_
    simp only [map_mul]; ring
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => e1 a ha b hb]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
    arg 2; ext a'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]

/-- **Local regularity at a common mark, padded version.** Same hypotheses as `local_dvd`; the
padding factors `f₁^{A-a}`, `g₁^{B-b}` only make the term more divisible. -/
theorem localH_dvd {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    {P u v f₁ g₁ α β α' β' : 𝕜[X]} {t₁ t₂ μ : 𝕜} {e d s x y : ℕ}
    (hu : P ^ e ∣ u) (hv : P ^ d ∣ v) (hα : α = P ^ s * α') (hβ : β = P ^ s * β')
    (hμ : P ∣ α' - C μ * β')
    (hT : ∀ a' < A, ∀ b' < B,
      (X - C μ) ^ (w - (e * (x + a') + d * (y + b'))) ∣ shift R t₁ t₂ A B a' b') :
    P ^ (s * w + (w - (e * x + d * y))) ∣
      PhiH R A B w (u + C t₁ * f₁) f₁ (v + C t₂ * g₁) g₁ α β := by
  rw [PhiH_expand]
  refine dvd_sum fun a' ha' => dvd_sum fun b' hb' => ?_
  rw [mem_range] at ha' hb'
  set Sh := shift R t₁ t₂ A B a' b' with hSh
  set N := w - (e * (x + a') + d * (y + b')) with hN
  obtain ⟨S, hS⟩ := hT a' ha' b' hb'
  rw [← hSh, ← hN] at hS
  by_cases h0 : Sh = 0
  · rw [h0, hom_zero, mul_zero]; exact dvd_zero _
  have hS0 : S ≠ 0 := by rintro rfl; simp [hS] at h0
  have hdeg : Sh.natDegree = N + S.natDegree := by
    rw [hS, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero μ)) hS0, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hShw := shift_natDegree_le hR t₁ t₂ A B a' b'
  rw [← hSh] at hShw
  have hNw : N ≤ w := by omega
  have hSd : S.natDegree ≤ w - N := by omega
  have hw : w = N + (w - N) := by omega
  have hhom : hom w Sh α β = (α - C μ * β) ^ N * hom (w - N) S α β := by
    rw [hS, ← hom_factor μ hSd N α β, ← hw]
  rw [hhom]
  have hlin : P ^ (s + 1) ∣ α - C μ * β := by
    rw [hα, hβ, show P ^ s * α' - C μ * (P ^ s * β') = P ^ s * (α' - C μ * β') by ring, pow_succ]
    exact mul_dvd_mul_left _ hμ
  have h1 : P ^ (e * a') ∣ u ^ a' * f₁ ^ (A - a') := by
    rw [pow_mul]; exact (pow_dvd_pow_of_dvd hu _).mul_right _
  have h2 : P ^ (d * b') ∣ v ^ b' * g₁ ^ (B - b') := by
    rw [pow_mul]; exact (pow_dvd_pow_of_dvd hv _).mul_right _
  have h3 : P ^ ((s + 1) * N) ∣ (α - C μ * β) ^ N := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hlin _
  have h4 : P ^ (s * (w - N)) ∣ hom (w - N) S α β :=
    hom_dvd_pow (hα ▸ dvd_mul_right _ _) (hβ ▸ dvd_mul_right _ _) _ _
  have htot := mul_dvd_mul (mul_dvd_mul h1 h2) (mul_dvd_mul h3 h4)
  rw [← pow_add, ← pow_add, ← pow_add] at htot
  refine (pow_dvd_pow P ?_).trans htot
  have k1 : s * (w - N) + s * N = s * w := by rw [← mul_add, Nat.sub_add_cancel hNw]
  have k2 : (s + 1) * N = s * N + N := by ring
  have k3 : e * (x + a') = e * x + e * a' := by ring
  have k4 : d * (y + b') = d * y + d * b' := by ring
  rw [k2]; rw [k3, k4] at hN
  generalize s * (w - N) = p1 at *
  generalize s * N = p2 at *
  generalize s * w = p3 at *
  omega

end JSP773.DSec1
