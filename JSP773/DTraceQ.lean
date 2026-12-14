import JSP773.DLCount

/-!
# The squared trace of a two-pole level family is quadratic with top coefficient `2 m³`

For `F` with `F.natDegree = 2 m`, `F 0 ≠ 0`, the level polynomials `levL F m c = F + c X^m` have
`2 m` roots (with multiplicity) for every `c`.  We show that
`S(c) = ∑_{t root} (wronL F m).eval t ^ 2 / t ^ (2 m)` is a quadratic polynomial in `c` whose
`c²` coefficient is `2 m³`.  The proof is Newton's identities for power sums (positive powers for
`F`, negative powers through `reverse F`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TraceQ

open Polynomial Finset

section Newton

variable {𝕜 : Type*} [Field 𝕜]

/-- Power sum of a multiset. -/
def psum (s : Multiset 𝕜) (r : ℕ) : 𝕜 := (s.map (· ^ r)).sum

/-- The monic polynomial with root multiset `s`. -/
def Qp (s : Multiset 𝕜) : 𝕜[X] := (s.map fun a => X - C a).prod

lemma psum_cons (a : 𝕜) (s : Multiset 𝕜) (r : ℕ) : psum (a ::ₘ s) r = a ^ r + psum s r := by
  simp [psum]

lemma psum_zero (s : Multiset 𝕜) : psum s 0 = Multiset.card s := by
  simp [psum]

lemma Qp_natDegree (s : Multiset 𝕜) : (Qp s).natDegree = Multiset.card s := by
  unfold Qp; exact natDegree_multiset_prod_X_sub_C_eq_card s

lemma Qp_monic (s : Multiset 𝕜) : (Qp s).Monic := by
  unfold Qp; exact monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a

lemma geom_X (a : 𝕜) (N : ℕ) :
    (X - C a) * ∑ r ∈ range (N + 1), C (a ^ r) * X ^ (N - r) = X ^ (N + 1) - C (a ^ (N + 1)) := by
  have h := geom_sum₂_mul (C a) (X : 𝕜[X]) (N + 1)
  simp only [Nat.add_sub_cancel] at h
  have h2 : ∑ r ∈ range (N + 1), C (a ^ r) * X ^ (N - r) =
      ∑ i ∈ range (N + 1), C a ^ i * X ^ (N - i) := by
    refine sum_congr rfl fun r _ => ?_; rw [C_pow]
  rw [h2, map_pow]
  linear_combination -h

lemma newton_rem (N : ℕ) (s : Multiset 𝕜) :
    ∃ R : 𝕜[X], (∀ j, Multiset.card s ≤ j → R.coeff j = 0) ∧
      X ^ (N + 1) * derivative (Qp s) =
        Qp s * ∑ r ∈ range (N + 1), C (psum s r) * X ^ (N - r) + R := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨-∑ r ∈ range (N + 1), C (psum 0 r) * X ^ (N - r), ?_, ?_⟩
    · intro j _; simp [psum]
    · simp [Qp]
  | cons a s ih =>
    obtain ⟨R, hR, hid⟩ := ih
    refine ⟨(X - C a) * R + C (a ^ (N + 1)) * Qp s, ?_, ?_⟩
    · intro j hj
      simp only [Multiset.card_cons] at hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [coeff_add, mul_comm, coeff_mul_X_sub_C, coeff_C_mul,
        hR j' (by omega), hR (j' + 1) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := Qp s) (by rw [Qp_natDegree]; omega)]
      simp
    · have hQ : Qp (a ::ₘ s) = (X - C a) * Qp s := by simp [Qp]
      have hg := geom_X a N
      have hps : ∑ r ∈ range (N + 1), C (psum (a ::ₘ s) r) * X ^ (N - r) =
          ∑ r ∈ range (N + 1), C (a ^ r) * X ^ (N - r) +
            ∑ r ∈ range (N + 1), C (psum s r) * X ^ (N - r) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
        rw [psum_cons, C_add]; ring
      rw [hps, hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      linear_combination (X - C a) * hid - Qp s * hg

/-- Newton's identity in coefficient form, for the monic `Qp s`. -/
lemma newton_coeff (s : Multiset 𝕜) {u : ℕ} (hu : u ≤ Multiset.card s) :
    ((Multiset.card s - u : ℕ) : 𝕜) * (Qp s).coeff (Multiset.card s - u) =
      ∑ r ∈ range (u + 1), psum s r * (Qp s).coeff (Multiset.card s - u + r) := by
  obtain ⟨R, hR, hid⟩ := newton_rem u s
  set d := Multiset.card s with hd
  have h := congrArg (fun p => p.coeff d) hid
  simp only [coeff_add, hR d le_rfl, add_zero, mul_sum, finsetSum_coeff] at h
  have hr : ∀ r ∈ range (u + 1), (Qp s * (C (psum s r) * X ^ (u - r))).coeff d =
      psum s r * (Qp s).coeff (d - u + r) := by
    intro r hr; rw [mem_range] at hr
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', if_pos (show u - r ≤ d by omega)]
    congr 2; omega
  rw [sum_congr rfl hr] at h
  rw [← h, coeff_X_pow_mul']
  split_ifs with h1
  · rw [coeff_derivative]
    have : d - (u + 1) + 1 = d - u := by omega
    rw [this, mul_comm]; congr 1
    rw [show d - u = (d - (u + 1)) + 1 by omega]; push_cast; ring
  · rw [show d - u = 0 by omega]; simp

end Newton


section QF

variable {𝕜 : Type*} [Field 𝕜]

/-- `f` is the quadratic `a + b c + γ c²` for some constant `a`. -/
def QF (f : 𝕜 → 𝕜) (b γ : 𝕜) : Prop := ∃ a, ∀ c, f c = a + b * c + γ * c ^ 2

variable {f g : 𝕜 → 𝕜} {b γ b' γ' : 𝕜}

lemma QF.congr (hf : QF f b γ) (h : ∀ c, g c = f c) (hb : b = b') (hγ : γ = γ') : QF g b' γ' := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a, fun c => by rw [h, ha, hb, hγ]⟩

lemma QF.const (a : 𝕜) : QF (fun _ => a) 0 0 := ⟨a, fun c => by ring⟩

lemma QF.id : QF (fun c : 𝕜 => c) 1 0 := ⟨0, fun c => by ring⟩

lemma QF.add (hf : QF f b γ) (hg : QF g b' γ') : QF (fun c => f c + g c) (b + b') (γ + γ') := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨a', ha'⟩ := hg
  exact ⟨a + a', fun c => by beta_reduce; rw [ha, ha']; ring⟩

lemma QF.sub (hf : QF f b γ) (hg : QF g b' γ') : QF (fun c => f c - g c) (b - b') (γ - γ') := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨a', ha'⟩ := hg
  exact ⟨a - a', fun c => by beta_reduce; rw [ha, ha']; ring⟩

lemma QF.cmul (k : 𝕜) (hf : QF f b γ) : QF (fun c => k * f c) (k * b) (k * γ) := by
  obtain ⟨a, ha⟩ := hf; exact ⟨k * a, fun c => by beta_reduce; rw [ha]; ring⟩

lemma QF.mulk (k : 𝕜) (hf : QF f b γ) : QF (fun c => f c * k) (b * k) (γ * k) := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a * k, fun c => by beta_reduce; rw [ha]; ring⟩

lemma QF.mul_id (hf : QF f b 0) : ∃ a, QF (fun c => f c * c) a b := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a, 0, fun c => by beta_reduce; rw [ha]; ring⟩

lemma QF.sum {ι : Type*} (s : Finset ι) (F : ι → 𝕜 → 𝕜) (B Γ : ι → 𝕜)
    (h : ∀ i ∈ s, QF (F i) (B i) (Γ i)) :
    QF (fun c => ∑ i ∈ s, F i c) (∑ i ∈ s, B i) (∑ i ∈ s, Γ i) := by
  classical
  choose! A hA using h
  exact ⟨∑ i ∈ s, A i, fun c => by
    beta_reduce; rw [sum_congr rfl fun i hi => hA i hi c, sum_add_distrib, sum_add_distrib, sum_mul, sum_mul]⟩

end QF

section Family

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount

lemma newton_P (P : 𝕜[X]) {u : ℕ} (hu : u ≤ P.natDegree) :
    P.leadingCoeff * psum P.roots u =
      ((P.natDegree - u : ℕ) : 𝕜) * P.coeff (P.natDegree - u) -
        ∑ r ∈ range u, psum P.roots r * P.coeff (P.natDegree - u + r) := by
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hP : C P.leadingCoeff * Qp P.roots = P := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hc : ∀ j, P.coeff j = P.leadingCoeff * (Qp P.roots).coeff j := fun j => by
    conv_lhs => rw [← hP]
    rw [coeff_C_mul]
  have hN := newton_coeff P.roots (u := u) (by rw [hcard]; exact hu)
  rw [hcard, sum_range_succ, show P.natDegree - u + u = P.natDegree by omega] at hN
  have h1 : (Qp P.roots).coeff P.natDegree = 1 := by
    have := (Qp_monic P.roots).coeff_natDegree; rwa [Qp_natDegree, hcard] at this
  rw [h1, mul_one] at hN
  have hs : ∑ r ∈ range u, psum P.roots r * P.coeff (P.natDegree - u + r) =
      P.leadingCoeff * ∑ r ∈ range u, psum P.roots r * (Qp P.roots).coeff (P.natDegree - u + r) := by
    rw [mul_sum]; exact sum_congr rfl fun r _ => by rw [hc]; ring
  rw [hs, hc]
  linear_combination -P.leadingCoeff * hN

lemma levL_coeff (D : 𝕜[X]) (m : ℕ) (c : 𝕜) (j : ℕ) :
    (levL D m c).coeff j = D.coeff j + if j = m then c else 0 := by
  simp [levL, coeff_C_mul_X_pow]

lemma levL_leadingCoeff {D : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (c : 𝕜) :
    (levL D m c).leadingCoeff = D.leadingCoeff := by
  rw [leadingCoeff, leadingCoeff, levL_natDegree hm hD, levL_coeff, hD, if_neg (by omega), add_zero]

/-- **Newton's identities for the level family.**  The `u`-th power sum of the roots of
`D + c X^m` is a quadratic in `c`; it is constant for `u < m`, has linear coefficient `-m/lc` at
`u = m`, and its `c²` coefficient vanishes except at `u = 2m`, where it is `m / lc²`. -/
theorem family (D : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (u : ℕ)
    (hu : u ≤ 2 * m) :
    ∃ b, QF (fun c => psum (levL D m c).roots u) b
        (if u = 2 * m then (m : 𝕜) / D.leadingCoeff ^ 2 else 0) ∧
      (u < m → b = 0) ∧ (u = m → b = -(m : 𝕜) / D.leadingCoeff) := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  have hlc : D.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by rintro rfl; rw [natDegree_zero] at hD; omega)
  set lc := D.leadingCoeff with hlcdef
  set p : ℕ → 𝕜 → 𝕜 := fun r c => psum (levL D m c).roots r with hp
  have hrec : ∀ c, p u c = lc⁻¹ * (((2 * m - u : ℕ) : 𝕜) * D.coeff (2 * m - u) +
      ((2 * m - u : ℕ) : 𝕜) * (if u = m then c else 0)
        - ∑ r ∈ range u, p r c * D.coeff (2 * m - u + r)
        - if m ≤ u then p (u - m) c * c else 0) := by
    intro c
    have h := newton_P (levL D m c) (u := u) (by rw [levL_natDegree hm hD]; exact hu)
    rw [levL_natDegree hm hD, levL_leadingCoeff hm hD] at h
    simp only [levL_coeff] at h
    have e1 : (2 * m - u = m) = (u = m) := propext (by omega)
    simp only [e1] at h
    have hT : ∑ r ∈ range u, psum (levL D m c).roots r *
        (D.coeff (2 * m - u + r) + if 2 * m - u + r = m then c else 0) =
        ∑ r ∈ range u, p r c * D.coeff (2 * m - u + r) +
          (if m ≤ u then p (u - m) c * c else 0) := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      split_ifs with hmu
      · rw [sum_eq_single (u - m)]
        · rw [if_pos (by omega)]
        · intro r _ hr; rw [if_neg (by omega), mul_zero]
        · intro h'; exact absurd (mem_range.mpr (by omega)) h'
      · exact sum_eq_zero fun r _ => by rw [if_neg (by omega), mul_zero]
    rw [hT] at h
    rw [eq_inv_mul_iff_mul_eq₀ hlc]
    linear_combination h
  have hIH : ∀ r < u, ∃ b, QF (p r) b (if r = 2 * m then (m : 𝕜) / lc ^ 2 else 0) ∧
      (r < m → b = 0) ∧ (r = m → b = -(m : 𝕜) / lc) := fun r hr => ih r hr (by omega)
  choose! B hB using hIH
  have hS : QF (fun c => ∑ r ∈ range u, p r c * D.coeff (2 * m - u + r))
      (∑ r ∈ range u, B r * D.coeff (2 * m - u + r)) 0 := by
    refine (QF.sum (range u) (fun r c => p r c * D.coeff (2 * m - u + r))
      (fun r => B r * D.coeff (2 * m - u + r))
      (fun r => (if r = 2 * m then (m : 𝕜) / lc ^ 2 else 0) * D.coeff (2 * m - u + r))
      fun r hr => (hB r (mem_range.mp hr)).1.mulk _).congr (fun c => rfl) rfl ?_
    exact sum_eq_zero fun r hr => by
      rw [if_neg (by have := mem_range.mp hr; omega), zero_mul]
  have hSle : u ≤ m → ∑ r ∈ range u, B r * D.coeff (2 * m - u + r) = 0 := fun hum =>
    sum_eq_zero fun r hr => by
      rw [(hB r (mem_range.mp hr)).2.1 (by have := mem_range.mp hr; omega), zero_mul]
  have hp0 : ∀ c, p 0 c = ((2 * m : ℕ) : 𝕜) := fun c => by
    simp only [hp, psum_zero, IsAlgClosed.card_roots_eq_natDegree, levL_natDegree hm hD]
  rcases lt_trichotomy u m with hum | rfl | hum
  · -- constant
    refine ⟨0, ?_, fun _ => rfl, fun h => absurd h (by omega)⟩
    rw [if_neg (by omega)]
    refine (((QF.const (((2 * m - u : ℕ) : 𝕜) * D.coeff (2 * m - u))).sub hS).cmul lc⁻¹).congr
      (fun c => ?_) ?_ (by ring)
    · rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_neg (by omega), if_neg (by omega)]; ring
    · rw [hSle hum.le]; ring
  · -- u = m
    refine ⟨-(u : 𝕜) / lc, ?_, fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
    rw [if_neg (by omega)]
    have hc0 : QF (fun c => p 0 c * c) ((2 * u : ℕ) : 𝕜) 0 :=
      (QF.id.cmul ((2 * u : ℕ) : 𝕜)).congr (fun c => by rw [hp0]) (by ring) (mul_zero _)
    refine (((((QF.const (((2 * u - u : ℕ) : 𝕜) * D.coeff (2 * u - u))).add
      (QF.id.cmul ((2 * u - u : ℕ) : 𝕜))).sub hS).sub hc0).cmul lc⁻¹).congr
      (fun c => ?_) ?_ (by ring)
    · rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_pos rfl, if_pos le_rfl, Nat.sub_self]
    · rw [hSle le_rfl, show 2 * u - u = u by omega]; push_cast; field_simp <;> ring
  · -- u > m
    have hpm := hB (u - m) (by omega)
    rcases eq_or_lt_of_le hu with hu2 | hu2
    · -- u = 2m
      subst hu2
      rw [show 2 * m - m = m by omega] at hpm
      have hpm' := hpm.1; rw [if_neg (by omega), hpm.2.2 (by omega)] at hpm'
      obtain ⟨a, ha⟩ := hpm'.mul_id
      refine ⟨lc⁻¹ * (0 - ∑ r ∈ range (2 * m), B r * D.coeff (2 * m - 2 * m + r) - a),
        ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      rw [if_pos rfl]
      refine (((QF.const (((2 * m - 2 * m : ℕ) : 𝕜) * D.coeff (2 * m - 2 * m))).sub hS).sub
        ha |>.cmul lc⁻¹).congr (fun c => ?_) (by ring) ?_
      · rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_neg (by omega), if_pos (by omega), show 2 * m - m = m by omega]; ring
      · field_simp; ring
    · rw [if_neg (by omega)] at hpm ⊢
      have hpm' := hpm.1; rw [hpm.2.1 (by omega)] at hpm'
      obtain ⟨a, ha⟩ := hpm'.mul_id
      refine ⟨lc⁻¹ * (0 - ∑ r ∈ range u, B r * D.coeff (2 * m - u + r) - a),
        ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      refine (((QF.const (((2 * m - u : ℕ) : 𝕜) * D.coeff (2 * m - u))).sub hS).sub
        ha |>.cmul lc⁻¹).congr (fun c => ?_) (by ring) (by ring)
      rw [show psum (levL D _ c).roots _ = p _ c from rfl, hrec c, if_neg (by omega), if_pos (by omega)]; ring

end Family


section Reverse

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount

lemma reverse_X_sub_C' {a : 𝕜} (ha : a ≠ 0) : reverse (X - C a) = C (-a) * (X - C a⁻¹) := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · simp [ha]
  · simp
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_X, coeff_C]

lemma reverse_Qp (s : Multiset 𝕜) (hs : ∀ a ∈ s, a ≠ 0) :
    reverse (Qp s) = C ((s.map fun a => -a).prod) * Qp (s.map Inv.inv) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Qp, Multiset.map_zero, Multiset.prod_zero]
    rw [← C_1, reverse_C, ← C_mul, mul_one]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ih' := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    simp only [Qp, Multiset.map_cons, Multiset.prod_cons] at ih' ⊢
    rw [reverse_mul_of_domain, reverse_X_sub_C' ha, ih', C_mul]; ring

lemma roots_reverse (P : 𝕜[X]) (hP0 : P.eval 0 ≠ 0) : (reverse P).roots = P.roots.map Inv.inv := by
  have hP : P ≠ 0 := by rintro rfl; simp at hP0
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hPe : C P.leadingCoeff * Qp P.roots = P := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hs : ∀ a ∈ P.roots, a ≠ 0 := fun a ha h0 => by
    subst h0; exact hP0 ((mem_roots hP).1 ha)
  have hne : P.leadingCoeff * (P.roots.map fun a => -a).prod ≠ 0 := by
    refine mul_ne_zero (leadingCoeff_ne_zero.2 hP) (Multiset.prod_ne_zero ?_)
    simp only [Multiset.mem_map, not_exists, not_and]
    intro a ha h; exact hs a ha (neg_eq_zero.mp h)
  conv_lhs => rw [← hPe]
  rw [reverse_mul_of_domain, reverse_C, reverse_Qp _ hs, ← mul_assoc, ← C_mul,
    roots_C_mul _ hne, Qp, roots_multiset_prod_X_sub_C]

lemma reverse_levL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    reverse (levL F m c) = levL (reverse F) m c := by
  ext n
  rw [coeff_reverse, levL_natDegree hm hF, levL_coeff, levL_coeff, coeff_reverse, hF]
  congr 1
  by_cases hn : n ≤ 2 * m
  · rw [revAt_le hn]
    have : (2 * m - n = m) = (n = m) := propext (by omega)
    simp only [this]
  · rw [revAt_eq_self_of_lt (by omega)]

lemma reverse_natDegree' {F : 𝕜[X]} {m : ℕ} (hF : F.natDegree = 2 * m) (hF0 : F.eval 0 ≠ 0) :
    (reverse F).natDegree = 2 * m := by
  rw [reverse_natDegree, hF, natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),
    Nat.sub_zero]

lemma reverse_leadingCoeff' {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) :
    (reverse F).leadingCoeff = F.eval 0 := by
  rw [reverse_leadingCoeff, trailingCoeff,
    natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),
    coeff_zero_eq_eval_zero]

end Reverse

section Square

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount

lemma wronL_coeff (F : 𝕜[X]) (m a : ℕ) :
    (wronL F m).coeff a = ((a : 𝕜) - m) * F.coeff a := by
  unfold wronL
  rw [coeff_sub, coeff_C_mul]
  rcases a with _ | a
  · rw [coeff_X_mul_zero]; push_cast; ring
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma dsum_single {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) (f : ℕ → ℕ → 𝕜) (v : 𝕜) :
    ∑ a ∈ s, ∑ b ∈ s, f a b * (if a = p then if b = p then v else 0 else 0) = f p p * v := by
  rw [sum_eq_single p (fun a _ ha => sum_eq_zero fun b _ => by rw [if_neg ha, mul_zero])
    (fun h => absurd hp h)]
  rw [sum_eq_single p (fun b _ hb => by rw [if_pos rfl, if_neg hb, mul_zero])
    (fun h => absurd hp h)]
  rw [if_pos rfl, if_pos rfl]

/-- The squared trace `∑_{t root of F + c X^m} W(t)² / t^{2m}`, `W = X F' - m F`. -/
def Sq (F : 𝕜[X]) (m : ℕ) (c : 𝕜) : 𝕜 :=
  ((levL F m c).roots.map fun t => ((wronL F m).eval t) ^ 2 / t ^ (2 * m)).sum

/-- **The squared trace is quadratic in the level, with top coefficient `2 m³`.** -/
theorem Sq_quad {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) : ∃ b, QF (Sq F m) b (2 * (m : 𝕜) ^ 3) := by
  set W := wronL F m with hWdef
  set N := 2 * m + 1 with hN
  have hWdeg : W.natDegree < N := by rw [hWdef, wronL_natDegree hm hF]; omega
  set G : ℕ → ℕ → 𝕜 → 𝕜 := fun a b c =>
    if 2 * m ≤ a + b then psum (levL F m c).roots (a + b - 2 * m)
    else psum (levL (reverse F) m c).roots (2 * m - (a + b)) with hG
  have hterm : ∀ t : 𝕜, t ≠ 0 → (W.eval t) ^ 2 / t ^ (2 * m) =
      ∑ a ∈ range N, ∑ b ∈ range N, W.coeff a * W.coeff b *
        (if 2 * m ≤ a + b then t ^ (a + b - 2 * m) else t⁻¹ ^ (2 * m - (a + b))) := by
    intro t ht
    rw [eval_eq_sum_range' hWdeg, sq, sum_mul_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · have : t ^ (a + b) = t ^ (2 * m) * t ^ (a + b - 2 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [div_eq_iff (pow_ne_zero _ ht)]
      calc _ = W.coeff a * W.coeff b * t ^ (a + b) := by ring
        _ = _ := by rw [this]; ring
    · have : t ^ (2 * m) = t ^ (a + b) * t ^ (2 * m - (a + b)) := by
        rw [← pow_add]; congr 1; omega
      rw [this, inv_pow]
      field_simp
      ring
  have hexp : ∀ c, Sq F m c =
      ∑ a ∈ range N, ∑ b ∈ range N, W.coeff a * W.coeff b * G a b c := by
    intro c
    have hne : ∀ t ∈ (levL F m c).roots, t ≠ 0 := fun t ht h0 => by
      subst h0
      have := (mem_roots (levL_ne_zero hm hF c)).1 ht
      rw [IsRoot, levL_eval_zero hm] at this; exact hF0 this
    have hrev : (levL (reverse F) m c).roots = (levL F m c).roots.map Inv.inv := by
      rw [← reverse_levL hm hF c]; exact roots_reverse _ (by rw [levL_eval_zero hm]; exact hF0)
    unfold Sq
    rw [Multiset.map_congr rfl fun t ht => hterm t (hne t ht), Multiset.sum_map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Multiset.sum_map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Multiset.sum_map_mul_left]
    congr 1
    simp only [hG]
    split_ifs
    · rfl
    · rw [hrev, psum, Multiset.map_map]; rfl
  set lc := F.leadingCoeff
  set f0 := F.eval 0
  have hlc : lc ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; rw [natDegree_zero] at hF; omega)
  set Γ : ℕ → ℕ → 𝕜 := fun a b =>
    (if a = 2 * m then if b = 2 * m then (m : 𝕜) / lc ^ 2 else 0 else 0) +
      (if a = 0 then if b = 0 then (m : 𝕜) / f0 ^ 2 else 0 else 0) with hΓ
  have hQ : ∀ a ∈ range N, ∀ b ∈ range N, ∃ B, QF (G a b) B (Γ a b) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    by_cases hab : 2 * m ≤ a + b
    · obtain ⟨B, hB, -, -⟩ := family F hm hF (a + b - 2 * m) (by omega)
      refine ⟨B, hB.congr (fun c => by simp only [hG, if_pos hab]) rfl ?_⟩
      simp only [hΓ]
      by_cases h2 : a = 2 * m ∧ b = 2 * m
      · rw [if_pos (by omega), if_pos h2.1, if_pos h2.2, if_neg (by omega)]; ring
      · rw [if_neg (by omega)]
        split_ifs <;> first | rfl | omega | ring
    · obtain ⟨B, hB, -, -⟩ := family (reverse F) hm (reverse_natDegree' hF hF0) (2 * m - (a + b))
        (by omega)
      refine ⟨B, hB.congr (fun c => by simp only [hG, if_neg hab]) rfl ?_⟩
      rw [reverse_leadingCoeff' hF0]
      simp only [hΓ]
      by_cases h0 : a = 0 ∧ b = 0
      · rw [if_pos (by omega), if_pos h0.1, if_pos h0.2, if_neg (by omega)]; ring
      · rw [if_neg (by omega)]
        split_ifs <;> first | rfl | omega | ring
  choose! Bq hBq using hQ
  have hall := QF.sum (range N) (fun a c => ∑ b ∈ range N, W.coeff a * W.coeff b * G a b c)
    (fun a => ∑ b ∈ range N, W.coeff a * W.coeff b * Bq a b)
    (fun a => ∑ b ∈ range N, W.coeff a * W.coeff b * Γ a b)
    fun a ha => QF.sum (range N) (fun b c => W.coeff a * W.coeff b * G a b c) _ _
      fun b hb => (hBq a ha b hb).cmul _
  refine ⟨_, hall.congr hexp rfl ?_⟩
  have hW2 : W.coeff (2 * m) = (m : 𝕜) * lc := by
    have : lc = F.coeff (2 * m) := by rw [← hF]; rfl
    rw [hWdef, wronL_coeff, this]; push_cast; ring
  have hW0 : W.coeff 0 = -(m : 𝕜) * f0 := by
    rw [hWdef, wronL_coeff, coeff_zero_eq_eval_zero]; push_cast; ring
  have hf0 : f0 ≠ 0 := hF0
  have h2m : 2 * m ∈ range N := mem_range.mpr (by omega)
  have h0 : 0 ∈ range N := mem_range.mpr (by omega)
  simp only [hΓ, mul_add, sum_add_distrib]
  rw [dsum_single h2m, dsum_single h0, hW2, hW0]
  have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp
  ring

end Square

end JSP773.TraceQ
