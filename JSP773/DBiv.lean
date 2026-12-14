import JSP773.DShift

/-!
# Appendix D §2: the weighted order in the grid deviation

Peilin Liu's proof that (7) preserves condition (3) assigns weights to the deviations: weight `e`
to the deviation in `X`, `d` to the one in `Y` and `1` to the one in `T`, and asks for weighted
order at least `w - e x - d y`. Only the `X` (resp. `Y`) deviation and `T` interact, so the
bookkeeping takes place in the bivariate ring `Biv 𝕜 = 𝕜[T][u]`, where `u` is the deviation at the
grid level under consideration.

`Wt P μ N` says that the coefficient of `u^s` in `P` vanishes to order `N - s` at `T = μ`; this is
the weighted order with weight one on `u`, which is what the three factors of the translated
summand produce. Multiplying adds the orders (`Wt_mul`) and `u^n` itself carries order `n`
(`Wt_X_pow`), so the whole argument is a short calculation once the translated summand is written
as a product.

`homA` is the degree-`k` homogenisation of `JSP773.DSec1.hom`, evaluated in an arbitrary
`𝕜`-algebra; the translated summand needs it at `α = T (u + c₁)`, `β = u + c₂`, which live in
`Biv 𝕜` rather than in `𝕜[X]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- Polynomials in the grid deviation `u` with coefficients polynomials in `T`. -/
abbrev Biv (𝕜 : Type*) [Field 𝕜] := Polynomial (Polynomial 𝕜)

/-! ### The weighted order -/

/-- The coefficient of `u^s` vanishes to order `N - s` at `T = μ`. -/
def Wt (P : Biv 𝕜) (μ : 𝕜) (N : ℕ) : Prop := ∀ s, (X - C μ) ^ (N - s) ∣ P.coeff s

lemma Wt_mono {P : Biv 𝕜} {μ : 𝕜} {M N : ℕ} (h : Wt P μ N) (hMN : M ≤ N) : Wt P μ M := fun s =>
  (pow_dvd_pow _ (by omega)).trans (h s)

lemma Wt_zero (P : Biv 𝕜) (μ : 𝕜) : Wt P μ 0 := fun s => by simp

lemma Wt_of_forall_dvd {P : Biv 𝕜} {μ : 𝕜} {N : ℕ} (h : ∀ s, (X - C μ) ^ N ∣ P.coeff s) :
    Wt P μ N := fun s => (pow_dvd_pow _ (by omega)).trans (h s)

lemma Wt_mul {P Q : Biv 𝕜} {μ : 𝕜} {M N : ℕ} (hP : Wt P μ M) (hQ : Wt Q μ N) :
    Wt (P * Q) μ (M + N) := by
  intro s
  rw [coeff_mul]
  refine dvd_sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : (X - C μ) ^ (M + N - s) ∣ (X - C μ) ^ ((M - x.1) + (N - x.2)) :=
    pow_dvd_pow _ (by omega)
  exact h1.trans (by rw [pow_add]; exact mul_dvd_mul (hP x.1) (hQ x.2))

lemma Wt_pow {P : Biv 𝕜} {μ : 𝕜} {M : ℕ} (hP : Wt P μ M) : ∀ n, Wt (P ^ n) μ (n * M)
  | 0 => by simpa using Wt_zero _ _
  | (n + 1) => by
    have := Wt_mul (Wt_pow hP n) hP
    rwa [← pow_succ, show n * M + M = (n + 1) * M by ring] at this

lemma Wt_sum {ι : Type*} {s : Finset ι} {f : ι → Biv 𝕜} {μ : 𝕜} {N : ℕ}
    (h : ∀ i ∈ s, Wt (f i) μ N) : Wt (∑ i ∈ s, f i) μ N := by
  intro t
  rw [finset_sum_coeff]
  exact dvd_sum fun i hi => h i hi t

lemma Wt_X_pow (μ : 𝕜) (n : ℕ) : Wt ((X : Biv 𝕜) ^ n) μ n := by
  intro s
  rw [coeff_X_pow]
  by_cases h : s = n
  · subst h; simp
  · rw [if_neg h]; exact dvd_zero _

/-- A `u`-monomial times anything: the coefficient below the monomial's degree vanishes. -/
lemma coeff_X_pow_mul_eq_zero (P : Biv 𝕜) {n s : ℕ} (h : s < n) :
    ((X : Biv 𝕜) ^ n * P).coeff s = 0 := by
  rw [mul_comm, coeff_mul_X_pow']
  exact if_neg (by omega)

/-! ### Homogenisation into an algebra -/

variable {S : Type*} [CommRing S] [Algebra 𝕜 S]

/-- Degree-`k` homogenisation of `p`, evaluated at a pair of elements of a `𝕜`-algebra. -/
def homA (k : ℕ) (p : 𝕜[X]) (α β : S) : S :=
  MvPolynomial.aeval ![α, β] (p.homogenize k)

lemma homA_mul {p q : 𝕜[X]} {k₁ k₂ : ℕ} (hp : p.natDegree ≤ k₁) (hq : q.natDegree ≤ k₂) (α β : S) :
    homA (k₁ + k₂) (p * q) α β = homA k₁ p α β * homA k₂ q α β := by
  simp [homA, homogenize_mul _ _ hp hq]

lemma homA_add (k : ℕ) (p q : 𝕜[X]) (α β : S) :
    homA k (p + q) α β = homA k p α β + homA k q α β := by
  simp [homA]

lemma homA_C_mul (k : ℕ) (c : 𝕜) (p : 𝕜[X]) (α β : S) :
    homA k (C c * p) α β = algebraMap 𝕜 S c * homA k p α β := by
  simp [homA, homogenize_C_mul]

lemma homA_zero (k : ℕ) (α β : S) : homA k (0 : 𝕜[X]) α β = 0 := by simp [homA]

lemma homA_finsum {ι : Type*} (s : Finset ι) (k : ℕ) (p : ι → 𝕜[X]) (α β : S) :
    homA k (∑ i ∈ s, p i) α β = ∑ i ∈ s, homA k (p i) α β := by
  simp [homA, homogenize_finsetSum]

lemma homA_lin (μ : 𝕜) (α β : S) :
    homA 1 (X - C μ) α β = α - algebraMap 𝕜 S μ * β := by
  simp [homA, homogenize_sub, homogenize_X, homogenize_C]

lemma homA_lin_pow (μ : 𝕜) (α β : S) (N : ℕ) :
    homA N ((X - C μ) ^ N) α β = (α - algebraMap 𝕜 S μ * β) ^ N := by
  induction N with
  | zero => simp [homA]
  | succ N ih =>
    rw [pow_succ, homA_mul (natDegree_pow_le.trans (by simp)) (by simp), ih, homA_lin, pow_succ]

/-- Pulling a linear factor out of the homogenisation. -/
lemma homA_factor (μ : 𝕜) {p : 𝕜[X]} {k : ℕ} (hp : p.natDegree ≤ k) (N : ℕ) (α β : S) :
    homA (N + k) ((X - C μ) ^ N * p) α β
      = (α - algebraMap 𝕜 S μ * β) ^ N * homA k p α β := by
  rw [homA_mul (natDegree_pow_le.trans (by simp)) hp, homA_lin_pow]

lemma homA_eq_sum (k : ℕ) (p : 𝕜[X]) (α β : S) :
    homA k p α β
      = ∑ kl ∈ antidiagonal k, algebraMap 𝕜 S (p.coeff kl.1) * α ^ kl.1 * β ^ kl.2 := by
  simp only [homA, homogenize, map_sum, MvPolynomial.aeval_monomial]
  refine sum_congr rfl fun kl _ => ?_
  rw [Finsupp.prod_pow]
  simp [Fin.prod_univ_two, mul_assoc]

end JSP773.DSec1
