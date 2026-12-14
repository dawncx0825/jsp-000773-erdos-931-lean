import JSP773.DBiv

/-!
# Appendix D §2: the weighted order with a weight on the deviation

`WtE P μ M e` is `Wt` with weight `e` on the deviation `u`: the coefficient of `u^s` vanishes to
order `M - e*s` at `T = μ`. Condition (3) assigns weight `e` to the `X`-deviation, so this is the
form in which the translated summand of (7) is estimated.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace JSP773.DSec1
open Polynomial Finset
variable {𝕜 : Type*} [Field 𝕜]

/-- The coefficient of `u^s` vanishes to order `M - e*s` at `T = μ`. -/
def WtE (P : Biv 𝕜) (μ : 𝕜) (M e : ℕ) : Prop := ∀ s, (X - C μ) ^ (M - e * s) ∣ P.coeff s

lemma WtE_mono {P : Biv 𝕜} {μ : 𝕜} {M N e : ℕ} (h : WtE P μ N e) (hMN : M ≤ N) :
    WtE P μ M e := fun s => (pow_dvd_pow _ (by omega)).trans (h s)

lemma WtE_zero (P : Biv 𝕜) (μ : 𝕜) (e : ℕ) : WtE P μ 0 e := fun s => by simp

lemma WtE_of_Wt {P : Biv 𝕜} {μ : 𝕜} {N e : ℕ} (h : Wt P μ N) (he : 1 ≤ e) :
    WtE P μ N e := by
  intro s
  have hs : s ≤ e * s := Nat.le_mul_of_pos_left s (by omega)
  exact (pow_dvd_pow _ (by omega)).trans (h s)

lemma WtE_mul {P Q : Biv 𝕜} {μ : 𝕜} {M N e : ℕ} (hP : WtE P μ M e) (hQ : WtE Q μ N e) :
    WtE (P * Q) μ (M + N) e := by
  intro s
  rw [coeff_mul]
  refine dvd_sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hes : e * s = e * x.1 + e * x.2 := by rw [← Nat.mul_add, hx]
  have h1 : (X - C μ) ^ (M + N - e * s) ∣ (X - C μ) ^ ((M - e * x.1) + (N - e * x.2)) :=
    pow_dvd_pow _ (by omega)
  exact h1.trans (by rw [pow_add]; exact mul_dvd_mul (hP x.1) (hQ x.2))

lemma WtE_pow {P : Biv 𝕜} {μ : 𝕜} {M e : ℕ} (hP : WtE P μ M e) :
    ∀ n, WtE (P ^ n) μ (n * M) e
  | 0 => by simpa using WtE_zero _ _ _
  | (n + 1) => by
    have := WtE_mul (WtE_pow hP n) hP
    rwa [← pow_succ, show n * M + M = (n + 1) * M by ring] at this

lemma WtE_sum {ι : Type*} {s : Finset ι} {f : ι → Biv 𝕜} {μ : 𝕜} {N e : ℕ}
    (h : ∀ i ∈ s, WtE (f i) μ N e) : WtE (∑ i ∈ s, f i) μ N e := by
  intro t
  rw [finset_sum_coeff]
  exact dvd_sum fun i hi => h i hi t

lemma WtE_neg {P : Biv 𝕜} {μ : 𝕜} {N e : ℕ} (h : WtE P μ N e) : WtE (-P) μ N e := by
  intro s
  rw [coeff_neg]
  exact (h s).neg_right

lemma WtE_sub {P Q : Biv 𝕜} {μ : 𝕜} {N e : ℕ} (hP : WtE P μ N e) (hQ : WtE Q μ N e) :
    WtE (P - Q) μ N e := by
  intro s
  rw [coeff_sub]
  exact dvd_sub (hP s) (hQ s)

/-- A `u`-constant whose single coefficient has order `M`. -/
lemma WtE_C {p : 𝕜[X]} {μ : 𝕜} {M e : ℕ} (h : (X - C μ) ^ M ∣ p) :
    WtE (C p : Biv 𝕜) μ M e := by
  intro s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simpa using h
  · rw [if_neg hs]; exact dvd_zero _

/-- Multiplying by `u^n` raises the weighted order by `e*n`. -/
lemma WtE_X_pow_mul {P : Biv 𝕜} {μ : 𝕜} {M e : ℕ} (hP : WtE P μ M e) (n : ℕ) :
    WtE ((X : Biv 𝕜) ^ n * P) μ (M + e * n) e := by
  intro s
  rw [mul_comm ((X : Biv 𝕜) ^ n) P, coeff_mul_X_pow']
  by_cases hs : n ≤ s
  · rw [if_pos hs]
    have hk : e * (s - n) + e * n = e * s := by rw [← Nat.mul_add]; congr 1; omega
    exact (pow_dvd_pow _ (by omega)).trans (hP (s - n))
  · rw [if_neg hs]; exact dvd_zero _

/-- `u^n` on its own. -/
lemma WtE_X_pow (μ : 𝕜) (e n : ℕ) : WtE ((X : Biv 𝕜) ^ n) μ (e * n) e := by
  have := WtE_X_pow_mul (WtE_zero (1 : Biv 𝕜) μ e) n
  rwa [mul_one, zero_add] at this

end JSP773.DSec1
