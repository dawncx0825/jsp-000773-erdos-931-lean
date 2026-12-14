import JSP773.StrictBound
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Appendix D §1 (one-pole case): regularity at common marks

`hom k S α β = ∑_{r ≤ k} S_r α^r β^{k-r}` is the degree-`k` homogenisation of a polynomial `S(T)`
evaluated at `(α, β)`. For a relation `R(X, Y, T) = ∑ R_{ab}(T) X^a Y^b` (`T`-degree `≤ w`),
`Φ = ∑ f^a g^b hom w R_{ab} (α, β)` is the cleared numerator of Peilin's differential (2).
The Taylor condition (3) at a common mark `τ` makes `Φ` vanish to the required order there.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- Degree-`k` homogenisation of `S`, evaluated at `(α, β)`. -/
def hom (k : ℕ) (S : 𝕜[X]) (α β : 𝕜[X]) : 𝕜[X] :=
  MvPolynomial.aeval ![α, β] (S.homogenize k)

lemma hom_mul {A B : 𝕜[X]} {k₁ k₂ : ℕ} (hA : A.natDegree ≤ k₁) (hB : B.natDegree ≤ k₂) (α β : 𝕜[X]) :
    hom (k₁ + k₂) (A * B) α β = hom k₁ A α β * hom k₂ B α β := by
  simp [hom, homogenize_mul _ _ hA hB]

lemma hom_add (k : ℕ) (A B α β : 𝕜[X]) : hom k (A + B) α β = hom k A α β + hom k B α β := by
  simp [hom]

lemma hom_C_mul (k : ℕ) (c : 𝕜) (A α β : 𝕜[X]) : hom k (C c * A) α β = C c * hom k A α β := by
  simp [hom, homogenize_C_mul]

lemma hom_sum {ι : Type*} (s : Finset ι) (k : ℕ) (c : ι → 𝕜) (A : ι → 𝕜[X]) (α β : 𝕜[X]) :
    hom k (∑ i ∈ s, C (c i) * A i) α β = ∑ i ∈ s, C (c i) * hom k (A i) α β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hom]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hom_add, hom_C_mul, ih]

lemma hom_zero (k : ℕ) (α β : 𝕜[X]) : hom k (0 : 𝕜[X]) α β = 0 := by simp [hom]

lemma hom_lin (μ : 𝕜) (α β : 𝕜[X]) : hom 1 (X - C μ) α β = α - C μ * β := by
  simp [hom, homogenize_sub, homogenize_X, homogenize_C]

lemma hom_lin_pow (μ : 𝕜) (α β : 𝕜[X]) (N : ℕ) :
    hom N ((X - C μ) ^ N) α β = (α - C μ * β) ^ N := by
  induction N with
  | zero => simp [hom]
  | succ N ih =>
    rw [pow_succ, hom_mul (natDegree_pow_le.trans (by simp)) (by simp), ih, hom_lin, pow_succ]

lemma hom_eq_sum (k : ℕ) (S α β : 𝕜[X]) :
    hom k S α β = ∑ kl ∈ antidiagonal k, C (S.coeff kl.1) * α ^ kl.1 * β ^ kl.2 := by
  simp only [hom, homogenize, map_sum, MvPolynomial.aeval_monomial]
  refine sum_congr rfl fun kl _ => ?_
  rw [Finsupp.prod_pow]
  simp [Fin.prod_univ_two, algebraMap_eq, mul_assoc]

lemma hom_finsum {ι : Type*} (s : Finset ι) (k : ℕ) (A : ι → 𝕜[X]) (α β : 𝕜[X]) :
    hom k (∑ i ∈ s, A i) α β = ∑ i ∈ s, hom k (A i) α β := by
  simp [hom, homogenize_finsetSum]

lemma hom_dvd_pow {P α β : 𝕜[X]} {s : ℕ} (hα : P ^ s ∣ α) (hβ : P ^ s ∣ β) (k : ℕ) (S : 𝕜[X]) :
    P ^ (s * k) ∣ hom k S α β := by
  rw [hom_eq_sum]
  refine dvd_sum fun kl hkl => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hkl
  have : s * k = s * kl.1 + s * kl.2 := by rw [← hkl]; ring
  rw [this, pow_add, pow_mul, pow_mul, mul_assoc]
  exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow_of_dvd hα _) (pow_dvd_pow_of_dvd hβ _)) _

lemma hom_factor (μ : 𝕜) {S : 𝕜[X]} {k : ℕ} (hS : S.natDegree ≤ k) (N : ℕ) (α β : 𝕜[X]) :
    hom (N + k) ((X - C μ) ^ N * S) α β = (α - C μ * β) ^ N * hom k S α β := by
  rw [hom_mul (natDegree_pow_le.trans (by simp)) hS, hom_lin_pow]

lemma pow_expand (u : 𝕜[X]) (t : 𝕜) {a A : ℕ} (ha : a < A) :
    (u + C t) ^ a = ∑ a' ∈ range A, C ((a.choose a' : 𝕜) * t ^ (a - a')) * u ^ a' := by
  rw [add_pow]
  rw [Finset.sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ A))]
  · refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_natCast]; ring
  · intro m _ hm
    have : a < m := by simpa using hm
    simp [Nat.choose_eq_zero_of_lt this]

/-- Taylor-shifted coefficient `R_{a'b'}` at the base point `(t₁, t₂)`. -/
def shift (R : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) (A B a' b' : ℕ) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ b ∈ range B,
    C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) * R a b

/-- Cleared numerator `Φ = ∑ f^a g^b hom_w(R_{ab})(α, β)`. -/
def Phi (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f g α β : 𝕜[X]) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ b ∈ range B, f ^ a * g ^ b * hom w (R a b) α β

lemma Phi_expand (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (u v : 𝕜[X]) (t₁ t₂ : 𝕜) (α β : 𝕜[X]) :
    Phi R A B w (u + C t₁) (v + C t₂) α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, u ^ a' * v ^ b' * hom w (shift R t₁ t₂ A B a' b') α β := by
  unfold Phi shift
  simp only [hom_finsum, hom_C_mul, Finset.mul_sum]
  have e1 : ∀ a ∈ range A, ∀ b ∈ range B, (u + C t₁) ^ a * (v + C t₂) ^ b * hom w (R a b) α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, u ^ a' * v ^ b' *
        (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
          hom w (R a b) α β) := by
    intro a ha b hb
    rw [pow_expand u t₁ (mem_range.mp ha), pow_expand v t₂ (mem_range.mp hb), sum_mul, sum_mul]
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

lemma shift_natDegree_le {R : ℕ → ℕ → 𝕜[X]} {w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (A B a' b' : ℕ) : (shift R t₁ t₂ A B a' b').natDegree ≤ w := by
  unfold shift
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  exact (natDegree_C_mul_le _ _).trans (hR a b)

/-- **Local regularity at a common mark.** If `f ≡ t₁` to order `e`, `g ≡ t₂` to order `d` at the
place `P`, both `α, β` vanish to order `s` with `α/β → μ`, and the Taylor-shifted coefficients satisfy
condition (3), then `Φ` vanishes to order `s w + (w - e x - d y)` at `P`. -/
theorem local_dvd {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    {P u v α β α' β' : 𝕜[X]} {t₁ t₂ μ : 𝕜} {e d s x y : ℕ}
    (hu : P ^ e ∣ u) (hv : P ^ d ∣ v) (hα : α = P ^ s * α') (hβ : β = P ^ s * β')
    (hμ : P ∣ α' - C μ * β')
    (hT : ∀ a' < A, ∀ b' < B,
      (X - C μ) ^ (w - (e * (x + a') + d * (y + b'))) ∣ shift R t₁ t₂ A B a' b') :
    P ^ (s * w + (w - (e * x + d * y))) ∣ Phi R A B w (u + C t₁) (v + C t₂) α β := by
  rw [Phi_expand]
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
  have h1 : P ^ (e * a') ∣ u ^ a' := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hu _
  have h2 : P ^ (d * b') ∣ v ^ b' := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hv _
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
