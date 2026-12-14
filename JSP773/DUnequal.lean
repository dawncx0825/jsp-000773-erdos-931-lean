import JSP773.DGrid

/-!
# Appendix D: the unequal-length assembly layer (seam prototype)

Seam lemmas between the branch exits and `IsEmpty (OnePoleData k ℓ)` / `IsEmpty (TwoPoleData k ℓ)`.
Mathlib-only: nothing here mentions `K`, `OnePoleData` or any OAI module, so it compiles
on its own and can be imported by the eventual assembly file.
-/

noncomputable section

namespace JSP773.DUn

open Polynomial Finset JSP773.Strict JSP773.DSec1

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-! ### 1. `hlone` from a symmetric-difference card bound -/

/-- A symmetric difference of card `≤ 1` gives the single point `tstar` every branch asks for. -/
theorem exists_tstar {S T : Finset 𝕜} (h : ((S \ T) ∪ (T \ S)).card ≤ 1) :
    ∃ tstar : 𝕜, ∀ τ : 𝕜, (τ ∈ S ∧ τ ∉ T) ∨ (τ ∈ T ∧ τ ∉ S) → τ = tstar := by
  rcases Finset.card_le_one.mp h with h1
  refine ⟨if hne : ((S \ T) ∪ (T \ S)).Nonempty then hne.choose else 0, ?_⟩
  intro τ hτ
  have hmem : τ ∈ (S \ T) ∪ (T \ S) := by
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hne : ((S \ T) ∪ (T \ S)).Nonempty := ⟨τ, hmem⟩
  rw [dif_pos hne]
  exact h1 τ hmem _ hne.choose_spec

/-- `Strict.marks` is `marksP` on the integer grid, definitionally: §3's branches state `hlone`
with `marksP`, `OnePoleStrict.symm_card` states its card bound with `marks`. -/
theorem marks_eq_marksP (f : 𝕜[X]) (k : ℕ) :
    marks f k = marksP (fun i : ℕ => (i : 𝕜)) f k := rfl

/-- `hlone` exactly as §3.1 and §3.2 ask for it, from a `marks` card bound. -/
theorem exists_tstar_marks {f g : 𝕜[X]} {k ℓ : ℕ}
    (h : ((marks f k \ marks g ℓ) ∪ (marks g ℓ \ marks f k)).card ≤ 1) :
    ∃ tstar : 𝕜, ∀ τ : 𝕜,
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧ τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧ τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) →
      τ = tstar :=
  exists_tstar h

/-! ### 2. Grid change: the integer grid `i ↦ i` versus Peilin's grid `t ↦ 2t - K` -/

/-- An affine change of the polynomial moves `marksP` from one grid to the other. -/
theorem marksP_affine {a b : 𝕜} (ha : a ≠ 0) {f : 𝕜[X]} (hf : 1 ≤ f.natDegree)
    {xs ys : ℕ → 𝕜} {k : ℕ} (hxy : ∀ i < k, xs i = a * ys i + b) :
    marksP xs (C a * f + C b) k = marksP ys f k := by
  have hdeg : (C a * f + C b).natDegree = f.natDegree := by
    rw [natDegree_add_C, natDegree_C_mul ha]
  have hf' : 1 ≤ (C a * f + C b).natDegree := by rw [hdeg]; exact hf
  ext τ
  rw [mem_marksP hf', mem_marksP hf]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [eval_add, eval_mul, eval_C, eval_C, hxy i hi] at h
    have := mul_left_cancel₀ ha (by linear_combination h : a * f.eval τ = a * ys i)
    exact this
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [eval_add, eval_mul, eval_C, eval_C, h, hxy i hi]

/-- `pg K t = 2t - K`, written locally so this file stays Mathlib-only. -/
def pgL (K : ℕ) (t : ℕ) : 𝕜 := 2 * (t : 𝕜) - K

/-- The one-pole grid change `f ↦ 2f - K` that §4 needs: the marked set is unchanged. -/
theorem marksP_pgL {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (K k : ℕ) :
    marksP (pgL (𝕜 := 𝕜) K) (C 2 * f - C (K : 𝕜)) k = marksP (fun i : ℕ => (i : 𝕜)) f k := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have : C (2 : 𝕜) * f - C (K : 𝕜) = C (2 : 𝕜) * f + C (-(K : 𝕜)) := by
    rw [map_neg]; ring
  rw [this]
  exact marksP_affine h2 hf (fun i _ => by simp [pgL]; ring)

theorem natDegree_two_mul_sub {f : 𝕜[X]} (c : 𝕜) :
    (C (2 : 𝕜) * f - C c).natDegree = f.natDegree := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have : C (2 : 𝕜) * f - C c = C (2 : 𝕜) * f + C (-c) := by rw [map_neg]; ring
  rw [this, natDegree_add_C, natDegree_C_mul h2]

/-! ### 3. Lowest terms: the slope `ρ = n/m` as a coprime pair `(p, q)` -/

/-- From degrees `1 ≤ m < n`, the slope in lowest terms.  `q = m / gcd`, `p = n / gcd`.
The last clause is the only thing the branches use it for: every slope hypothesis of §3.1 and
§4 is a degree inequality `A * m ≤ B * n` (or its strict mirror) rewritten in `(p, q)`. -/
theorem exists_pq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ 1 ≤ q ∧ q < p ∧ 2 ≤ p ∧ m * p = n * q ∧
      (∀ A B : ℕ, (A * m ≤ B * n ↔ (A : ℤ) * q ≤ (p : ℤ) * B)) ∧
      (∀ A B : ℕ, (A * n < B * m ↔ (A : ℤ) * p < (q : ℤ) * B)) := by
  have hd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ (by omega)
  set d := Nat.gcd m n with hddef
  set q := m / d with hqdef
  set p := n / d with hpdef
  have hq : q * d = m := Nat.div_mul_cancel (hddef ▸ Nat.gcd_dvd_left m n)
  have hp : p * d = n := Nat.div_mul_cancel (hddef ▸ Nat.gcd_dvd_right m n)
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hq; omega
    · exact h
  have hqp : q < p := by
    by_contra hcon
    push_neg at hcon
    have : p * d ≤ q * d := Nat.mul_le_mul_right _ hcon
    omega
  refine ⟨p, q, (Nat.coprime_div_gcd_div_gcd hd).symm, hq1, hqp, by omega, ?_, ?_, ?_⟩
  · calc m * p = (q * d) * p := by rw [hq]
      _ = n * q := by rw [← hp]; ring
  · intro A B
    constructor
    · intro h
      have h' : (A * q) * d ≤ (B * p) * d := by
        calc (A * q) * d = A * m := by rw [← hq]; ring
          _ ≤ B * n := h
          _ = (B * p) * d := by rw [← hp]; ring
      have : A * q ≤ B * p := Nat.le_of_mul_le_mul_right h' hd
      push_cast
      nlinarith [this]
    · intro h
      have hn : A * q ≤ B * p := by
        have : (A : ℤ) * q ≤ (B : ℤ) * p := by linarith [h]
        exact_mod_cast (by push_cast; linarith [this] : ((A * q : ℕ) : ℤ) ≤ ((B * p : ℕ) : ℤ))
      calc A * m = (A * q) * d := by rw [← hq]; ring
        _ ≤ (B * p) * d := Nat.mul_le_mul_right _ hn
        _ = B * n := by rw [← hp]; ring
  · intro A B
    constructor
    · intro h
      have h' : (A * p) * d < (B * q) * d := by
        calc (A * p) * d = A * n := by rw [← hp]; ring
          _ < B * m := h
          _ = (B * q) * d := by rw [← hq]; ring
      have : A * p < B * q := Nat.lt_of_mul_lt_mul_right h'
      push_cast
      nlinarith [this]
    · intro h
      have hn : A * p < B * q := by
        have : (A : ℤ) * p < (B : ℤ) * q := by linarith [h]
        exact_mod_cast (by push_cast; linarith [this] : ((A * p : ℕ) : ℤ) < ((B * q : ℕ) : ℤ))
      calc A * n = (A * p) * d := by rw [← hp]; ring
        _ < (B * q) * d := by exact (Nat.mul_lt_mul_right hd).mpr hn
        _ = B * m := by rw [← hq]; ring


/-- **The whole arithmetic seam of §3.1, in one step.**  Input: the two degree inequalities of
Appendix A (`lower_degree_bound`, `strict_degree_bound`) with `ℕ` subtraction, plus `m < n`.
Output: exactly the `(pn, qn)` package `DPar.excluded_of_cond1_all` asks for. -/
theorem cond1_pq {m n k ℓ : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hk1 : 1 ≤ k) (hl1 : 1 ≤ ℓ)
    (hlow : (k - 1) * m ≤ ℓ * n) (hhigh : (ℓ - 1) * n < k * m) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ 1 ≤ q ∧ q < p ∧ 2 ≤ p ∧
      (m : ℤ) * p = (n : ℤ) * q ∧
      ((k : ℤ) - 1) * q ≤ (p : ℤ) * ℓ ∧
      (p : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * q := by
  obtain ⟨p, q, hcop, hq1, hqp, hp2, hpq, htr1, htr2⟩ := exists_pq hm hmn
  refine ⟨p, q, hcop, hq1, hqp, hp2, by exact_mod_cast hpq, ?_, ?_⟩
  · have h := (htr1 (k - 1) ℓ).mp hlow
    have hcast : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by
      push_cast [Nat.cast_sub hk1]; ring
    rw [hcast] at h
    linarith [h]
  · have h := (htr2 (ℓ - 1) k).mp hhigh
    have hcast : (((ℓ - 1 : ℕ)) : ℤ) = (ℓ : ℤ) - 1 := by
      push_cast [Nat.cast_sub hl1]; ring
    rw [hcast] at h
    linarith [h]

end JSP773.DUn
