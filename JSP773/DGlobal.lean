import JSP773.DLocal
import JSP773.DGrid

/-!
# Appendix D §1, global part (one-pole case)

With `α = c_A f' Q(g)`, `β = c_B g' P(f)` (`P, Q` the grid products), the differential (2) is
`Φ / Den` with `Den = P(f)^(w-x) Q(g)^(w-y)`. Condition (3) at all common marks forces
`Den ∣ (X - t*)^(w-1) Φ`, where `t*` is the (at most one) unmatched mark.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

def alphaP (cA : 𝕜) (ys : ℕ → 𝕜) (f g : 𝕜[X]) (ℓ : ℕ) : 𝕜[X] := C cA * derivative f * gridP ys g ℓ
def betaP (cB : 𝕜) (xs : ℕ → 𝕜) (f g : 𝕜[X]) (k : ℕ) : 𝕜[X] := C cB * derivative g * gridP xs f k
def Den (xs ys : ℕ → 𝕜) (f g : 𝕜[X]) (k ℓ w x y : ℕ) : 𝕜[X] :=
  gridP xs f k ^ (w - x) * gridP ys g ℓ ^ (w - y)

lemma rootMultiplicity_pow' {p : 𝕜[X]} (hp : p ≠ 0) (t : 𝕜) (n : ℕ) :
    rootMultiplicity t (p ^ n) = n * rootMultiplicity t p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]; ring

/-- Writing `f - i = (X - τ)^(q+1) u` gives `f' = (X - τ)^q (C (q+1) u + (X - τ) u')`. -/
lemma derivative_of_factor {f u : 𝕜[X]} {τ v : 𝕜} {q : ℕ}
    (hu : f - C v = (X - C τ) ^ (q + 1) * u) :
    derivative f = (X - C τ) ^ q * (C ((q : 𝕜) + 1) * u + (X - C τ) * derivative u) := by
  have hf : f = (X - C τ) ^ (q + 1) * u + C v := by rw [← hu]; ring
  rw [hf, derivative_add, derivative_C, add_zero, derivative_mul, derivative_pow,
    derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  simp only [map_add, map_natCast, C_1, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
  ring

/-- Factor `f - C v = (X - τ)^(q+1) u` with `u(τ) ≠ 0`, where `q + 1` is the multiplicity. -/
lemma factor_at {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {τ v : 𝕜} (hτ : f.eval τ = v) :
    ∃ q u, rootMultiplicity τ (f - C v) = q + 1 ∧ f - C v = (X - C τ) ^ (q + 1) * u ∧ u.eval τ ≠ 0 := by
  obtain ⟨u, hu, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (sub_C_ne_zero hf v) τ
  have hpos : 0 < rootMultiplicity τ (f - C v) :=
    (rootMultiplicity_pos (sub_C_ne_zero hf v)).mpr (by simp [IsRoot, hτ])
  refine ⟨rootMultiplicity τ (f - C v) - 1, u, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hpos]; exact hu
  · rwa [dvd_iff_isRoot, IsRoot] at hnd

/-- **Common marks.** Condition (3) at the level pair `(i, j)` makes `Φ` divisible by the local
part `(X - τ)^((w-x) e + (w-y) d)` of `Den`. -/
theorem common_dvd {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    {τ : 𝕜} {i j : ℕ} (hi : i < k) (hj : j < ℓ) (hfi : f.eval τ = xs i) (hgj : g.eval τ = ys j)
    (hT : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    (X - C τ) ^ ((w - x) * rootMultiplicity τ (f - C (xs i)) +
        (w - y) * rootMultiplicity τ (g - C (ys j))) ∣
      Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  obtain ⟨q, u, hq, hu, hu0⟩ := factor_at hf hfi
  obtain ⟨q', v, hq', hv, hv0⟩ := factor_at hg hgj
  rw [hq, hq']
  set P := X - C τ
  set Rg := ∏ j' ∈ (range ℓ).erase j, (g - C (ys j'))
  set Sf := ∏ i' ∈ (range k).erase i, (f - C (xs i'))
  set α' := C cA * (C ((q : 𝕜) + 1) * u + P * derivative u) * v * Rg
  set β' := C cB * (C ((q' : 𝕜) + 1) * v + P * derivative v) * u * Sf
  have hα : alphaP cA ys f g ℓ = P ^ (q + q' + 1) * α' := by
    rw [alphaP, derivative_of_factor hu, gridP_split hj, hv]; ring
  have hβ : betaP cB xs f g k = P ^ (q + q' + 1) * β' := by
    rw [betaP, derivative_of_factor hv, gridP_split hi, hu]; ring
  have hdPk : dPg xs k i ≠ 0 := dPg_ne_zero hxs hi
  have hq1 : ((q : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hq1' : ((q' : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q'
  have hμ : P ∣ α' - C (cA * ((q + 1 : ℕ) : 𝕜) * dPg ys ℓ j / (cB * ((q' + 1 : ℕ) : 𝕜) * dPg xs k i)) * β' := by
    rw [dvd_iff_isRoot, IsRoot]
    simp only [α', β', P, eval_sub, eval_mul, eval_C, eval_add, eval_X, sub_self, zero_mul,
      add_zero, Rg, Sf, eval_restP hgj, eval_restP hfi]
    push_cast
    field_simp
    ring
  have hfu : f = (f - C (xs i)) + C (xs i) := by ring
  have hgv : g = (g - C (ys j)) + C (ys j) := by ring
  have key := local_dvd (P := P) (x := x) (y := y) hR ⟨u, hu⟩ ⟨v, hv⟩
    hα hβ hμ (hT (q + 1) (q' + 1) (by omega) (by omega))
  rw [← hfu, ← hgv] at key
  refine (pow_dvd_pow P ?_).trans key
  have k1 : (w - x) * (q + 1) + x * (q + 1) = w * (q + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hxw]
  have k2 : (w - y) * (q' + 1) + y * (q' + 1) = w * (q' + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hyw]
  have k3 : (q + q' + 1) * w + w = w * (q + 1) + w * (q' + 1) := by ring
  have k4 : (q + 1) * x = x * (q + 1) := by ring
  have k5 : (q' + 1) * y = y * (q' + 1) := by ring
  rw [k4, k5]
  generalize (w - x) * (q + 1) = p1 at *
  generalize x * (q + 1) = p2 at *
  generalize w * (q + 1) = p3 at *
  generalize (w - y) * (q' + 1) = p4 at *
  generalize y * (q' + 1) = p5 at *
  generalize w * (q' + 1) = p6 at *
  generalize (q + q' + 1) * w = p7 at *
  omega

lemma phi_dvd_of {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f g α β P : 𝕜[X]} {s : ℕ}
    (hα : P ^ s ∣ α) (hβ : P ^ s ∣ β) : P ^ (s * w) ∣ Phi R A B w f g α β :=
  dvd_sum fun _ _ => dvd_sum fun _ _ => Dvd.dvd.mul_left (hom_dvd_pow hα hβ _ _) _

lemma lone_arith {e w x : ℕ} (he : 1 ≤ e) (hx : 1 ≤ x) (hxw : x ≤ w) :
    (w - x) * e ≤ (w - 1) + (e - 1) * w := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + (x' + 1) := ⟨w - (x' + 1), by omega⟩
  have h1 : w' + (x' + 1) - (x' + 1) = w' := by omega
  have h2 : w' + (x' + 1) - 1 = w' + x' := by omega
  rw [h1, h2, Nat.add_sub_cancel]
  nlinarith

/-- A mark of `f` alone: `Φ` vanishes to order `(e-1) w` there, which together with the
prefactor `(X - τ)^(w-1)` covers `(X - τ)^((w-x) e)`. -/
theorem lone_f_dvd {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) {k ℓ : ℕ} {cA cB : 𝕜}
    (hxs : Set.InjOn xs (range k : Set ℕ))
    {R : ℕ → ℕ → 𝕜[X]} {A B w x : ℕ} (hx : 1 ≤ x) (hxw : x ≤ w) {τ : 𝕜} (hτ : τ ∈ marksP xs f k) :
    (X - C τ) ^ ((w - x) * rootMultiplicity τ (gridP xs f k)) ∣
      (X - C τ) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  set e := rootMultiplicity τ (gridP xs f k) with he
  have he' : e = rootMultiplicity τ (derivative f) + 1 := by rw [he, mult_gridP hxs hf, if_pos hτ]
  have h1 : (X - C τ) ^ (e - 1) ∣ alphaP cA ys f g ℓ := by
    rw [he', Nat.add_sub_cancel, alphaP, mul_comm (C cA), mul_assoc]
    exact Dvd.dvd.mul_right (pow_rootMultiplicity_dvd _ _) _
  have h2 : (X - C τ) ^ (e - 1) ∣ betaP cB xs f g k := by
    rw [betaP]
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.sub_le e 1)).trans (pow_rootMultiplicity_dvd _ _)) _
  refine (pow_dvd_pow _ (lone_arith (by omega) hx hxw)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ (phi_dvd_of h1 h2)

theorem lone_g_dvd {f g : 𝕜[X]} (hg : 1 ≤ g.natDegree) {k ℓ : ℕ} {cA cB : 𝕜}
    (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {R : ℕ → ℕ → 𝕜[X]} {A B w y : ℕ} (hy : 1 ≤ y) (hyw : y ≤ w) {τ : 𝕜} (hτ : τ ∈ marksP ys g ℓ) :
    (X - C τ) ^ ((w - y) * rootMultiplicity τ (gridP ys g ℓ)) ∣
      (X - C τ) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  set e := rootMultiplicity τ (gridP ys g ℓ) with he
  have he' : e = rootMultiplicity τ (derivative g) + 1 := by rw [he, mult_gridP hys hg, if_pos hτ]
  have h1 : (X - C τ) ^ (e - 1) ∣ alphaP cA ys f g ℓ := by
    rw [alphaP]
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.sub_le e 1)).trans (pow_rootMultiplicity_dvd _ _)) _
  have h2 : (X - C τ) ^ (e - 1) ∣ betaP cB xs f g k := by
    rw [he', Nat.add_sub_cancel, betaP, mul_comm (C cB), mul_assoc]
    exact Dvd.dvd.mul_right (pow_rootMultiplicity_dvd _ _) _
  refine (pow_dvd_pow _ (lone_arith (by omega) hy hyw)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ (phi_dvd_of h1 h2)

/-- **Regularity of the differential.** Under condition (3) at every pair of levels and with all
lone marks at `t*`, `Den ∣ (X - t*)^(w-1) Φ`. -/
theorem den_dvd {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    Den xs ys f g k ℓ w x y ∣
      (X - C tstar) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) := by
  set q := (X - C tstar) ^ (w - 1) * Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)
  by_cases hq : q = 0
  · rw [hq]; exact dvd_zero _
  have hF := gridP_ne_zero (xs := xs) hf k
  have hG := gridP_ne_zero (xs := ys) hg ℓ
  have hD : Den xs ys f g k ℓ w x y ≠ 0 := mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ hG)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := Den xs ys f g k ℓ w x y) IsAlgClosed.card_roots_eq_natDegree]
  rw [C_mul_dvd (leadingCoeff_ne_zero.mpr hD), Multiset.prod_X_sub_C_dvd_iff_le_roots hq,
    Multiset.le_iff_count]
  intro τ
  rw [count_roots, count_roots, le_rootMultiplicity_iff hq, Den,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ hG)),
    rootMultiplicity_pow' hF, rootMultiplicity_pow' hG]
  by_cases hfm : τ ∈ marksP xs f k <;> by_cases hgm : τ ∈ marksP ys g ℓ
  · obtain ⟨i, hi, hfi⟩ := (mem_marksP hf).mp hfm
    obtain ⟨j, hj, hgj⟩ := (mem_marksP hg).mp hgm
    have e1 : rootMultiplicity τ (gridP xs f k) = rootMultiplicity τ (f - C (xs i)) := by
      rw [mult_gridP hxs hf, if_pos hfm, mult_sub_C hf, if_pos hfi]
    have e2 : rootMultiplicity τ (gridP ys g ℓ) = rootMultiplicity τ (g - C (ys j)) := by
      rw [mult_gridP hys hg, if_pos hgm, mult_sub_C hg, if_pos hgj]
    rw [e1, e2]
    exact Dvd.dvd.mul_left (common_dvd hf hg hxs hcB hR hxw hyw hi hj hfi hgj (hT i hi j hj)) _
  · have h0 : rootMultiplicity τ (gridP ys g ℓ) = 0 := by rw [mult_gridP hys hg, if_neg hgm]
    rw [h0, mul_zero, add_zero]
    have := hlone τ (Or.inl ⟨hfm, hgm⟩); subst this
    exact lone_f_dvd hf hxs hx hxw hfm
  · have h0 : rootMultiplicity τ (gridP xs f k) = 0 := by rw [mult_gridP hxs hf, if_neg hfm]
    rw [h0, mul_zero, zero_add]
    have := hlone τ (Or.inr ⟨hgm, hfm⟩); subst this
    exact lone_g_dvd hg hys hy hyw hgm
  · rw [mult_gridP hxs hf, if_neg hfm, mult_gridP hys hg, if_neg hgm]; simp

/-! ### Degrees and the slack -/

/-- The monomial term `f^a g^b c_r α^r β^(w-r)` of `Φ`. -/
def term (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (f g α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) : 𝕜[X] :=
  f ^ p.1 * g ^ p.2.1 * (C ((R p.1 p.2.1).coeff p.2.2) * α ^ p.2.2 * β ^ (w - p.2.2))

lemma phi_eq_sum (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f g α β : 𝕜[X]) :
    Phi R A B w f g α β = ∑ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), term R w f g α β p := by
  unfold Phi
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [hom_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  rfl

lemma natDegree_alphaP {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA : 𝕜}
    (hcA : cA ≠ 0) (ℓ : ℕ) :
    (alphaP cA ys f g ℓ).natDegree = (f.natDegree - 1) + ℓ * g.natDegree := by
  rw [alphaP, mul_assoc, natDegree_C_mul hcA,
    natDegree_mul (derivative_ne_zero' hf) (gridP_ne_zero (xs := ys) hg ℓ), natDegree_derivative,
    natDegree_gridP hg]

lemma natDegree_betaP {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cB : 𝕜}
    (hcB : cB ≠ 0) (k : ℕ) :
    (betaP cB xs f g k).natDegree = (g.natDegree - 1) + k * f.natDegree := by
  rw [betaP, mul_assoc, natDegree_C_mul hcB,
    natDegree_mul (derivative_ne_zero' hg) (gridP_ne_zero (xs := xs) hf k), natDegree_derivative,
    natDegree_gridP hf]

lemma alphaP_ne_zero {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA : 𝕜}
    (hcA : cA ≠ 0) (ℓ : ℕ) : alphaP cA ys f g ℓ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcA) (derivative_ne_zero' hf)) (gridP_ne_zero (xs := ys) hg ℓ)

lemma betaP_ne_zero {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cB : 𝕜}
    (hcB : cB ≠ 0) (k : ℕ) : betaP cB xs f g k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcB) (derivative_ne_zero' hg)) (gridP_ne_zero (xs := xs) hf k)

/-- Exponent of the term `(a, b, r)`. -/
def expo (k ℓ m n w : ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  p.1 * m + p.2.1 * n + p.2.2 * ((m - 1) + ℓ * n) + (w - p.2.2) * ((n - 1) + k * m)

/-- `m` times Peilin's slack `D = I + ρ J` of (4), with `A = k - 1`, `B = ℓ - 1`, `ρ = n/m`. -/
def slack (k ℓ m n w x y : ℕ) (p : ℕ × ℕ × ℕ) : ℤ :=
  m * (((p.2.2 : ℤ) - x) * ((k : ℤ) - 1) - x - p.1) +
    n * (((w : ℤ) - p.2.2 - y) * ((ℓ : ℤ) - 1) - y - p.2.1)

lemma natDegree_term {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA cB : 𝕜}
    (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (p : ℕ × ℕ × ℕ)
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    (term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p).natDegree =
      expo k ℓ f.natDegree g.natDegree w p := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hα := alphaP_ne_zero (ys := ys) hf hg hcA ℓ
  have hβ := betaP_ne_zero (xs := xs) hf hg hcB k
  rw [term, mul_assoc (C _), natDegree_mul (mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hg0))
      (mul_ne_zero (C_ne_zero.mpr hc) (mul_ne_zero (pow_ne_zero _ hα) (pow_ne_zero _ hβ))),
    natDegree_mul (pow_ne_zero _ hf0) (pow_ne_zero _ hg0), natDegree_C_mul hc,
    natDegree_mul (pow_ne_zero _ hα) (pow_ne_zero _ hβ), natDegree_pow, natDegree_pow,
    natDegree_pow, natDegree_pow, natDegree_alphaP hf hg hcA, natDegree_betaP hf hg hcB, expo]
  ring

lemma natDegree_den {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (k ℓ w x y : ℕ) :
    (Den xs ys f g k ℓ w x y).natDegree = (w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) := by
  rw [Den, natDegree_mul (pow_ne_zero _ (gridP_ne_zero (xs := xs) hf k)) (pow_ne_zero _ (gridP_ne_zero (xs := ys) hg ℓ)),
    natDegree_pow, natDegree_pow, natDegree_gridP hf, natDegree_gridP hg]

/-- `deg(term) + w + m D = deg Den`: Peilin's "leading power `t^{-w-mD}`". -/
lemma slack_identity {k ℓ m n w x y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxw : x ≤ w) (hyw : y ≤ w) {p : ℕ × ℕ × ℕ} (hr : p.2.2 ≤ w) :
    ((expo k ℓ m n w p + w : ℕ) : ℤ) + slack k ℓ m n w x y p =
      (((w - x) * (k * m) + (w - y) * (ℓ * n) : ℕ) : ℤ) := by
  simp only [expo, slack]
  push_cast [Nat.cast_sub hm, Nat.cast_sub hn, Nat.cast_sub hr, Nat.cast_sub hxw, Nat.cast_sub hyw]
  ring

lemma term_ne_zero {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA cB : 𝕜}
    (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (p : ℕ × ℕ × ℕ)
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p ≠ 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hg0))
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ (alphaP_ne_zero (ys := ys) hf hg hcA ℓ)))
      (pow_ne_zero _ (betaP_ne_zero (xs := xs) hf hg hcB k)))

lemma term_eq_zero {R : ℕ → ℕ → 𝕜[X]} {w : ℕ} {f g α β : 𝕜[X]} {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 = 0) : term R w f g α β p = 0 := by
  simp [term, hc]

/-- **Appendix D §1 (one-pole case).** Let `R(X, Y, T) = ∑ R_{ab}(T) X^a Y^b` have `T`-degree
`≤ w` and satisfy condition (3) at every pair of grid levels, with every lone mark at `t*`. If every
monomial of `R` has positive slack (4), then no monomial can be the unique one of least slack. -/
theorem no_unique_least_slack {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    (hpos : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 < slack k ℓ f.natDegree g.natDegree w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (huniq : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), p ≠ p₀ →
      (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
        slack k ℓ f.natDegree g.natDegree w x y p₀ < slack k ℓ f.natDegree g.natDegree w x y p) :
    False := by
  set S := range A ×ˢ (range B ×ˢ range (w + 1))
  set α := alphaP cA ys f g ℓ
  set β := betaP cB xs f g k
  obtain ⟨E₀, hE₀⟩ : ∃ E, E = expo k ℓ f.natDegree g.natDegree w p₀ := ⟨_, rfl⟩
  have hr : ∀ p ∈ S, p.2.2 ≤ w := fun p hp => by
    simp only [S, mem_product, mem_range] at hp; omega
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) := ⟨_, rfl⟩
  have hid : ∀ p ∈ S, ((expo k ℓ f.natDegree g.natDegree w p + w : ℕ) : ℤ) +
      slack k ℓ f.natDegree g.natDegree w x y p = (D : ℤ) := fun p hp => hD ▸
    slack_identity hf hg hxw hyw (hr p hp)
  have hlt : ∀ p ∈ S, p ≠ p₀ → (R p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p < E₀ := by
    intro p hp hne hc
    have h1 := hid p hp; have h2 := hid p₀ hp₀; have h3 := huniq p hp hne hc
    rw [← hE₀] at h2; push_cast at h1 h2; omega
  have hcoeff : (Phi R A B w f g α β).coeff E₀ ≠ 0 := by
    rw [phi_eq_sum, finset_sum_coeff, sum_eq_single p₀]
    · have hd := natDegree_term (xs := xs) (ys := ys) (k := k) (ℓ := ℓ) hf hg hcA hcB R w p₀ hc₀
      rw [hE₀, ← hd, coeff_natDegree, leadingCoeff_ne_zero]
      exact term_ne_zero (xs := xs) (ys := ys) hf hg hcA hcB R w p₀ hc₀
    · intro p hp hne
      by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
      · rw [term_eq_zero hc, coeff_zero]
      · apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
        exact hlt p hp hne hc
    · exact fun h => absurd hp₀ h
  have hdegle : (Phi R A B w f g α β).natDegree ≤ E₀ := by
    rw [phi_eq_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [term_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
      by_cases hpp : p = p₀
      · rw [hpp, hE₀]
      · exact (hlt p hp hpp hc).le
  have hdeg : (Phi R A B w f g α β).natDegree = E₀ :=
    natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  have hΦ : Phi R A B w f g α β ≠ 0 := by
    intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  have hq : (X - C tstar) ^ (w - 1) * Phi R A B w f g α β ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ
  have hdvd := den_dvd hf hg hxs hys hcB hR hx hy hxw hyw hlone hT
  have hle := natDegree_le_of_dvd hdvd hq
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ, natDegree_pow, natDegree_X_sub_C,
    mul_one, hdeg, natDegree_den hf hg, ← hD] at hle
  have h2 := hid p₀ hp₀
  have h3 := hpos p₀ hp₀ hc₀
  rw [← hE₀] at h2
  push_cast at h2
  omega

/-- Condition (3) only needs coprime `(e, d)`: a common factor leaves the point `T = eW/(dZ)`
unchanged and lowers the required multiplicity. -/
theorem taylor_of_coprime {cA cB Dl Dk : 𝕜} {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ} {t₁ t₂ : 𝕜}
    (h : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → Nat.Coprime e d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * Dl / (cB * d * Dk))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R t₁ t₂ A B a' b') :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * Dl / (cB * d * Dk))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R t₁ t₂ A B a' b' := by
  intro e d he hd a' ha' b' hb'
  set g := Nat.gcd e d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ he
  obtain ⟨e', he'⟩ := Nat.gcd_dvd_left e d
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_right e d
  rw [← hg] at he' hd'
  have he1 : 1 ≤ e' := by
    rcases Nat.eq_zero_or_pos e' with h0 | h0
    · rw [h0, mul_zero] at he'; omega
    · exact h0
  have hd1 : 1 ≤ d' := by
    rcases Nat.eq_zero_or_pos d' with h0 | h0
    · rw [h0, mul_zero] at hd'; omega
    · exact h0
  have hcop : Nat.Coprime e' d' := by
    have := Nat.coprime_div_gcd_div_gcd (m := e) (n := d) hg0
    rwa [← hg, he', hd', Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have key := h e' d' he1 hd1 hcop a' ha' b' hb'
  have hlam : cA * (e : 𝕜) * Dl / (cB * d * Dk) = cA * e' * Dl / (cB * d' * Dk) := by
    rw [he', hd']; push_cast
    have : (g : 𝕜) ≠ 0 := by exact_mod_cast hg0.ne'
    by_cases hB : cB * d' * Dk = 0
    · have : cB * ((g : 𝕜) * d') * Dk = 0 := by
        rw [show cB * ((g : 𝕜) * d') * Dk = g * (cB * d' * Dk) by ring, hB, mul_zero]
      rw [this, hB, div_zero, div_zero]
    · rw [show cA * ((g : 𝕜) * e') * Dl = g * (cA * e' * Dl) by ring,
        show cB * ((g : 𝕜) * d') * Dk = g * (cB * d' * Dk) by ring, mul_div_mul_left _ _ this]
  rw [hlam]
  refine (pow_dvd_pow _ ?_).trans key
  rw [he', hd']
  have : e' * (x + a') + d' * (y + b') ≤ g * e' * (x + a') + g * d' * (y + b') := by
    have h1 : e' * (x + a') ≤ g * e' * (x + a') := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hg0
    have h2 : d' * (y + b') ≤ g * d' * (y + b') := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hg0
    omega
  omega

end JSP773.DSec1
