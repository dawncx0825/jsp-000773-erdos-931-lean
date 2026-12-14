import JSP773.TriC2Chk
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Appendix C (k = ℓ = 3): the formal local expansion (plan_C §1.4 steps 1–3, task T7)

The marked-point argument of plan_C §1.4 expands

  `x^w J = unit · Σ_{X,Y,D₁,D₂} c(X, Y, D₁, D₂; p, q) · ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}`,

and the certificate says that the coefficients of weight `pX + qY + ΣD₁ + ΣD₂ < w` vanish.  This
file is the **formal** side of that expansion: a polynomial ring `Pol = ℤ[ϖ_f, ϖ_g, S_i, T_i]` with
just enough coefficient calculus to identify the coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` with
the data `JSP773.TriC0.subCoef` / `binom` are built from.  Nothing analytic happens here;
`RatFunc` does not occur.

Main contents:
* `Var`, `Pol`, `mon`, `key` — the monomial `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` as an exponent vector;
* `Avoids` — "this polynomial does not use the variable `v`", with its closure properties, and
  `coeff_mul_split`, which splits a coefficient of a product of polynomials in disjoint variables;
* `prodL`, `coeff_prodL` — **the key lemma**: the coefficient of `S^D` in `∏_{i ∈ l} (a ε_i + S_i)`
  is `a^{|l| − |D|} · subCoef l D`, which is exactly how `TriC0.subCoef` is specified;
* `wpol`, `coeff_wpol` — the function-factor polynomial `Σ_Z fac(Z, a) ϖ^Z` of plan_C §1.4 step 2
  (binomial expansion at an outer level, a single power at the centre level);
* `labsOf`, `eq_key` — every exponent vector with bounded labels *is* a `key`, so a statement about
  all `key`s is a statement about all monomials;
* `monomial_key` — the monomial as a product of powers, the form the analytic layer evaluates.
-/

noncomputable section

namespace JSP773.TriC2

open JSP773.TriC0 MvPolynomial

/-- The variables of the local expansion: the two function factors `ϖ_f`, `ϖ_g` (plan_C §1.4
step 2) and the jet error terms `S_i`, `T_i` (step 1). -/
inductive Var where
  /-- `ϖ_f`: `f² − 1` at an outer level, `f` at the centre level. -/
  | wf : Var
  /-- `ϖ_g`. -/
  | wg : Var
  /-- The error term `S_i` of `x^i F_i = r(p(−1)^{i−1} + S_i)`. -/
  | S : ℕ → Var
  /-- The error term `T_i` of `x^i G_i = h(q(−1)^{i−1} + T_i)`. -/
  | T : ℕ → Var
  deriving DecidableEq

/-- The coefficient ring of the formal expansion. -/
abbrev Pol : Type := MvPolynomial Var ℤ

/-- `ε_i = (−1)^{i−1}`, in the form `TriC0.subCoef` uses. -/
def eps (i : ℕ) : ℤ := if i % 2 == 0 then -1 else 1

lemma injective_S : Function.Injective Var.S := fun _ _ h => by cases h; rfl

lemma injective_T : Function.Injective Var.T := fun _ _ h => by cases h; rfl

/-! ## Monomials -/

/-- `S^D` resp. `T^D` as an exponent vector. -/
def mon (ctor : ℕ → Var) : List ℕ → (Var →₀ ℕ)
  | [] => 0
  | i :: D => Finsupp.single (ctor i) 1 + mon ctor D

/-- The exponent vector of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}`. -/
def key (Xf Yg : ℕ) (D₁ D₂ : List ℕ) : Var →₀ ℕ :=
  Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg + mon Var.S D₁ + mon Var.T D₂

lemma mon_apply_of_ne {ctor : ℕ → Var} {v : Var} (h : ∀ i, ctor i ≠ v) :
    ∀ D : List ℕ, mon ctor D v = 0
  | [] => rfl
  | i :: D => by
    rw [mon, Finsupp.add_apply, mon_apply_of_ne h D, Finsupp.single_apply, if_neg (h i), add_zero]

lemma mon_apply {ctor : ℕ → Var} (hinj : Function.Injective ctor) (i : ℕ) :
    ∀ D : List ℕ, mon ctor D (ctor i) = D.count i
  | [] => rfl
  | j :: D => by
    rw [mon, Finsupp.add_apply, mon_apply hinj i D, Finsupp.single_apply, List.count_cons]
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, if_pos (by simp)]
      omega
    · rw [if_neg (fun hc => h (hinj hc)), if_neg (show ¬((j == i) = true) by simpa using h)]
      omega

lemma mon_perm (ctor : ℕ → Var) {D D' : List ℕ} (h : D.Perm D') : mon ctor D = mon ctor D' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [mon, mon, ih]
  | swap x y l => rw [mon, mon, mon, mon, add_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

lemma mon_cons_erase (ctor : ℕ → Var) {i : ℕ} {D : List ℕ} (h : i ∈ D) :
    mon ctor D = Finsupp.single (ctor i) 1 + mon ctor (D.erase i) :=
  mon_perm ctor (List.perm_cons_erase h)

lemma mon_eq_zero_iff {ctor : ℕ → Var} (hinj : Function.Injective ctor) {D : List ℕ} :
    mon ctor D = 0 ↔ D = [] := by
  constructor
  · intro h
    cases D with
    | nil => rfl
    | cons i D =>
      exfalso
      have hv := congrArg (fun x : Var →₀ ℕ => x (ctor i)) h
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
      rw [mon_apply hinj i (i :: D)] at hv
      simp [List.count_cons] at hv
  · rintro rfl
    rfl

/-! ## Polynomials avoiding a variable -/

/-- `P` does not use the variable `v`. -/
def Avoids (v : Var) (P : Pol) : Prop := ∀ m : Var →₀ ℕ, m v ≠ 0 → P.coeff m = 0

/-- `X v` as a monomial. -/
lemma X_eq_monomial (v : Var) : (X v : Pol) = monomial (Finsupp.single v 1) 1 := by
  rw [← pow_one (X v : Pol), X_pow_eq_monomial]

lemma avoids_C (v : Var) (a : ℤ) : Avoids v (C a) := by
  intro m hm
  rw [coeff_C, if_neg]
  rintro rfl
  exact hm rfl

lemma avoids_X {v w : Var} (h : w ≠ v) : Avoids v (X w) := by
  intro m hm
  rw [X_eq_monomial, coeff_monomial]
  refine if_neg fun hc => hm ?_
  rw [← hc, Finsupp.single_apply, if_neg h]

lemma avoids_add {v : Var} {P Q : Pol} (hP : Avoids v P) (hQ : Avoids v Q) : Avoids v (P + Q) := by
  intro m hm
  rw [MvPolynomial.coeff_add, hP m hm, hQ m hm, add_zero]

lemma avoids_mul {v : Var} {P Q : Pol} (hP : Avoids v P) (hQ : Avoids v Q) :
    Avoids v (P * Q) := by
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : x.1 v = 0
  · have h2 : x.2 v ≠ 0 := by
      intro h2
      refine hm ?_
      have hxv := congrArg (fun y : Var →₀ ℕ => y v) hx
      simp only [Finsupp.add_apply] at hxv
      omega
    rw [hQ x.2 h2, mul_zero]
  · rw [hP x.1 h1, zero_mul]

lemma avoids_zero (v : Var) : Avoids v (0 : Pol) := by
  intro m _
  simp

lemma avoids_one (v : Var) : Avoids v (1 : Pol) := by
  have h : (1 : Pol) = C 1 := by rw [map_one]
  rw [h]
  exact avoids_C v 1

lemma avoids_pow {v : Var} {P : Pol} (hP : Avoids v P) (n : ℕ) : Avoids v (P ^ n) := by
  induction n with
  | zero => simpa using avoids_one v
  | succ k ih => rw [pow_succ]; exact avoids_mul ih hP

lemma avoids_sum {v : Var} {ι : Type*} {s : Finset ι} {P : ι → Pol}
    (hP : ∀ i ∈ s, Avoids v (P i)) : Avoids v (∑ i ∈ s, P i) := by
  induction s using Finset.cons_induction with
  | empty =>
    intro m hm
    rw [Finset.sum_empty]
    exact avoids_zero v m hm
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact avoids_add (hP i (Finset.mem_cons_self i s))
      (ih fun j hj => hP j (Finset.mem_cons_of_mem hj))

lemma avoids_listSum {v : Var} : ∀ {L : List Pol}, (∀ P ∈ L, Avoids v P) → Avoids v L.sum
  | [], _ => by
    intro m hm
    rw [List.sum_nil]
    exact avoids_zero v m hm
  | P :: L, h => by
    rw [List.sum_cons]
    exact avoids_add (h P (by simp)) (avoids_listSum fun Q hQ => h Q (by simp [hQ]))

/-- **Splitting a coefficient of a product of polynomials in disjoint variables.** -/
lemma coeff_mul_split {P Q : Pol} {A : Var → Prop}
    (hP : ∀ v, A v → Avoids v P) (hQ : ∀ v, ¬ A v → Avoids v Q)
    (m₁ m₂ : Var →₀ ℕ) (h₁ : ∀ v, A v → m₁ v = 0) (h₂ : ∀ v, ¬ A v → m₂ v = 0) :
    (P * Q).coeff (m₁ + m₂) = P.coeff m₁ * Q.coeff m₂ := by
  rw [coeff_mul]
  refine Finset.sum_eq_single_of_mem (m₁, m₂) (Finset.mem_antidiagonal.2 rfl) ?_
  · rintro ⟨u, u'⟩ hu hne
    rw [Finset.mem_antidiagonal] at hu
    by_contra hc
    have hcu : P.coeff u ≠ 0 := fun h => hc (by rw [h, zero_mul])
    have hcu' : Q.coeff u' ≠ 0 := fun h => hc (by rw [h, mul_zero])
    have hu1 : ∀ v, A v → u v = 0 := fun v hv => by
      by_contra h
      exact hcu (hP v hv u h)
    have hu2 : ∀ v, ¬ A v → u' v = 0 := fun v hv => by
      by_contra h
      exact hcu' (hQ v hv u' h)
    have happ : ∀ v, u v + u' v = m₁ v + m₂ v := fun v => by
      have hv := congrArg (fun y : Var →₀ ℕ => y v) hu
      simpa using hv
    have heq1 : u = m₁ := by
      ext v
      by_cases hv : A v
      · rw [hu1 v hv, h₁ v hv]
      · have hvv := happ v
        rw [hu2 v hv, h₂ v hv] at hvv
        omega
    have heq2 : u' = m₂ := by
      ext v
      by_cases hv : A v
      · have hvv := happ v
        rw [hu1 v hv, h₁ v hv] at hvv
        omega
      · rw [hu2 v hv, h₂ v hv]
    exact hne (by rw [heq1, heq2])

/-! ## The jet factor `∏ (a ε_i + S_i)` -/

/-- One factor `a ε_i + S_i`. -/
def facL (ctor : ℕ → Var) (a : ℤ) (i : ℕ) : Pol := C (a * eps i) + X (ctor i)

/-- `∏_{i ∈ l} (a ε_i + S_i)`. -/
def prodL (ctor : ℕ → Var) (a : ℤ) : List ℕ → Pol
  | [] => 1
  | i :: l => facL ctor a i * prodL ctor a l

lemma avoids_prodL {v : Var} {ctor : ℕ → Var} (h : ∀ i, ctor i ≠ v) (a : ℤ) :
    ∀ l : List ℕ, Avoids v (prodL ctor a l)
  | [] => avoids_one v
  | i :: l => by
    rw [prodL, facL]
    exact avoids_mul (avoids_add (avoids_C v _) (avoids_X (h i))) (avoids_prodL h a l)

/-- `subCoef l D = 0` once `D` is too long to be a sub-multiset of `l`. -/
lemma subCoef_eq_zero_of_lt : ∀ (l D : List ℕ), l.length < D.length → subCoef l D = 0
  | [], [], h => by simp at h
  | [], _ :: _, _ => rfl
  | i :: l, D, h => by
    rw [subCoef, subCoef_eq_zero_of_lt l D (by simp only [List.length_cons] at h; omega)]
    by_cases hD : D.contains i
    · have hmem : i ∈ D := by simpa using hD
      rw [if_pos hD, subCoef_eq_zero_of_lt l (D.erase i) ?_]
      · ring
      · rw [List.length_erase_of_mem hmem]
        simp only [List.length_cons] at h
        omega
    · rw [if_neg hD]
      ring

private lemma le_or_lt' (a b : ℕ) : b ≤ a ∨ a < b := by omega

private lemma pow_succ_sub (a : ℤ) {n k : ℕ} (h : k ≤ n) : a ^ (n + 1 - k) = a * a ^ (n - k) := by
  have hn : n + 1 - k = (n - k) + 1 := by omega
  rw [hn, pow_succ]
  ring

/-- **The coefficient of `S^D` in `∏_{i ∈ l} (a ε_i + S_i)`** is `a^{|l| − |D|} subCoef l D`:
this is the specification of `TriC0.subCoef` (plan_C §1.4 step 1). -/
theorem coeff_prodL {ctor : ℕ → Var} (hinj : Function.Injective ctor) (a : ℤ) :
    ∀ (l D : List ℕ),
      (prodL ctor a l).coeff (mon ctor D) = a ^ (l.length - D.length) * subCoef l D
  | [], D => by
    rw [prodL, coeff_one]
    by_cases hD : D = []
    · subst hD
      rw [show mon ctor ([] : List ℕ) = 0 from rfl, if_pos rfl, subCoef]
      simp
    · rw [if_neg (fun hc => hD ((mon_eq_zero_iff hinj).1 hc.symm)),
        subCoef_eq_zero_of_lt [] D (by
          simp only [List.length_nil]
          exact List.length_pos_iff.2 hD)]
      ring
  | i :: l, D => by
    have hIH := coeff_prodL hinj a l D
    rw [prodL, facL, add_mul, MvPolynomial.coeff_add, coeff_C_mul, hIH, mul_comm (X (ctor i) : Pol) _,
      coeff_mul_X']
    have hmemiff : ctor i ∈ (mon ctor D).support ↔ i ∈ D := by
      rw [Finsupp.mem_support_iff, mon_apply hinj i D]
      simp [List.count_eq_zero]
    rw [subCoef]
    simp only [eps]
    by_cases hD : i ∈ D
    · have hsub : mon ctor D - Finsupp.single (ctor i) 1 = mon ctor (D.erase i) := by
        rw [mon_cons_erase ctor hD]
        exact add_tsub_cancel_left _ _
      rw [if_pos (hmemiff.2 hD), hsub, coeff_prodL hinj a l (D.erase i),
        if_pos (show D.contains i = true by simpa using hD)]
      have hlen : (D.erase i).length = D.length - 1 := List.length_erase_of_mem hD
      have hD1 : 1 ≤ D.length := List.length_pos_iff.2 (by rintro rfl; simp at hD)
      simp only [List.length_cons]
      rcases le_or_lt' l.length D.length with hle | hlt
      · rw [hlen, pow_succ_sub a hle]
        have h2 : l.length - (D.length - 1) = l.length - D.length + 1 := by omega
        rw [h2, pow_succ]
        ring
      · rw [subCoef_eq_zero_of_lt l D hlt]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
        · have h0 : l.length + 1 - D.length = 0 := by omega
          have h1 : l.length - (D.length - 1) = 0 := by omega
          have h2 : l.length - D.length = 0 := by omega
          rw [hlen, h0, h1, h2]
          ring
        · rw [subCoef_eq_zero_of_lt l (D.erase i) (by rw [hlen]; omega)]
          ring
    · rw [if_neg (fun hc => hD (hmemiff.1 hc)),
        if_neg (show ¬(D.contains i = true) by simpa using hD)]
      simp only [List.length_cons]
      rcases le_or_lt' l.length D.length with hle | hlt
      · rw [pow_succ_sub a hle]
        ring
      · rw [subCoef_eq_zero_of_lt l D hlt]
        ring

/-! ## The function factor `Σ_Z fac(Z) ϖ^Z` -/

/-- The factor a row with exponent `a` contributes at level `Z`, as an integer: this is exactly
the `fac` of `TriC0.rowAgg` (outer level: the binomial `C(a, Z − A)` coming from `(1 + ϖ)^a`;
centre level: `[s + 2a = Z]`). -/
def facI (center : Bool) (sBase aBase Z a : ℕ) : ℤ :=
  if center then (if sBase + 2 * a == Z then 1 else 0)
  else if Z < aBase then 0 else (binom a (Z - aBase) : ℤ)

/-- The function-factor polynomial `Σ_{Z ≤ bound} fac(Z, a) ϖ^Z` (plan_C §1.4 step 2). -/
def wpol (center : Bool) (sBase aBase bound a : ℕ) (v : Var) : Pol :=
  ∑ Z ∈ Finset.range (bound + 1), C (facI center sBase aBase Z a) * X v ^ Z

lemma avoids_wpol {v w : Var} (h : v ≠ w) (center : Bool) (sBase aBase bound a : ℕ) :
    Avoids w (wpol center sBase aBase bound a v) :=
  avoids_sum fun Z _ => avoids_mul (avoids_C w _) (avoids_pow (avoids_X h) Z)

lemma coeff_wpol (center : Bool) (sBase aBase bound a Z : ℕ) (v : Var) :
    (wpol center sBase aBase bound a v).coeff (Finsupp.single v Z)
      = if Z < bound + 1 then facI center sBase aBase Z a else 0 := by
  have hterm : ∀ Z' : ℕ, (C (facI center sBase aBase Z' a) * X v ^ Z' : Pol).coeff
      (Finsupp.single v Z) = if Z' = Z then facI center sBase aBase Z' a else 0 := by
    intro Z'
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : Z' = Z
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg]
      intro hc
      exact h (by simpa using congrArg (fun x : Var →₀ ℕ => x v) hc)
  rw [wpol, coeff_sum]
  by_cases h : Z < bound + 1
  · rw [if_pos h, Finset.sum_eq_single Z]
    · rw [hterm Z, if_pos rfl]
    · intro Z' _ hne
      rw [hterm Z', if_neg hne]
    · intro hns
      exact absurd (Finset.mem_range.2 h) hns
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun Z' hZ' => ?_
    rw [hterm Z', if_neg]
    intro hc
    subst hc
    exact h (Finset.mem_range.1 hZ')

/-! ## Every exponent vector is a `key` -/

/-- The canonical label list of an exponent vector, for labels `< N`. -/
def labsOf (ctor : ℕ → Var) (m : Var →₀ ℕ) (N : ℕ) : List ℕ :=
  (List.range N).flatMap fun i => List.replicate (m (ctor i)) i

lemma count_labsOf {ctor : ℕ → Var} (hinj : Function.Injective ctor) (m : Var →₀ ℕ) :
    ∀ (N i : ℕ), i < N → (labsOf ctor m N).count i = m (ctor i)
  | 0, i, h => absurd h (by omega)
  | N + 1, i, h => by
    have hsplit : labsOf ctor m (N + 1)
        = labsOf ctor m N ++ List.replicate (m (ctor N)) N := by
      rw [labsOf, labsOf, List.range_succ, List.flatMap_append]
      simp
    rw [hsplit, List.count_append, List.count_replicate]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · rw [count_labsOf hinj m N i hlt, if_neg (show ¬((N == i) = true) by simp; omega)]
      omega
    · rw [List.count_eq_zero_of_not_mem, if_pos (show (i == i) = true by simp)]
      · omega
      · intro hmem
        rw [labsOf, List.mem_flatMap] at hmem
        obtain ⟨j, hj, hji⟩ := hmem
        rw [List.mem_replicate] at hji
        have hjN : j < i := List.mem_range.1 hj
        omega

/-- **Every exponent vector whose labels are `< N` is a `key`.** -/
lemma eq_key (m : Var →₀ ℕ) (N : ℕ) (hS : ∀ i, N ≤ i → m (Var.S i) = 0)
    (hT : ∀ i, N ≤ i → m (Var.T i) = 0) :
    m = key (m Var.wf) (m Var.wg) (labsOf Var.S m N) (labsOf Var.T m N) := by
  have hnotmem : ∀ (ctor : ℕ → Var) (i : ℕ), N ≤ i → i ∉ labsOf ctor m N := by
    intro ctor i hi hmem
    rw [labsOf, List.mem_flatMap] at hmem
    obtain ⟨j, hj, hji⟩ := hmem
    rw [List.mem_replicate] at hji
    have hjN : j < N := List.mem_range.1 hj
    omega
  ext v
  rw [key]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  cases v with
  | wf =>
    rw [if_pos rfl, if_neg (by simp),
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.S i ≠ Var.wf),
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.T i ≠ Var.wf)]
    ring
  | wg =>
    rw [if_neg (by simp), if_pos rfl,
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.S i ≠ Var.wg),
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.T i ≠ Var.wg)]
    ring
  | S i =>
    rw [if_neg (by simp), if_neg (by simp), mon_apply injective_S i,
      mon_apply_of_ne (fun j => by simp : ∀ j, Var.T j ≠ Var.S i)]
    rcases Nat.lt_or_ge i N with hlt | hle
    · rw [count_labsOf injective_S m N i hlt]
      ring
    · rw [hS i hle, List.count_eq_zero_of_not_mem (hnotmem Var.S i hle)]
      ring
  | T i =>
    rw [if_neg (by simp), if_neg (by simp), mon_apply injective_T i,
      mon_apply_of_ne (fun j => by simp : ∀ j, Var.S j ≠ Var.T i)]
    rcases Nat.lt_or_ge i N with hlt | hle
    · rw [count_labsOf injective_T m N i hlt]
      ring
    · rw [hT i hle, List.count_eq_zero_of_not_mem (hnotmem Var.T i hle)]
      ring

/-! ## The monomial as a product of powers -/

lemma monomial_mon (ctor : ℕ → Var) :
    ∀ D : List ℕ, (monomial (mon ctor D) (1 : ℤ) : Pol) = (D.map fun i => X (ctor i)).prod
  | [] => by
    rw [mon, List.map_nil, List.prod_nil]
    show (monomial (0 : Var →₀ ℕ)) (1 : ℤ) = (1 : Pol)
    rw [monomial_zero']
    exact map_one C
  | i :: D => by
    rw [mon, List.map_cons, List.prod_cons, ← monomial_mon ctor D, X_eq_monomial,
      monomial_mul, mul_one]

/-- The monomial `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` with coefficient `a`, as a product of powers. -/
lemma monomial_key (Xf Yg : ℕ) (D₁ D₂ : List ℕ) (a : ℤ) :
    (monomial (key Xf Yg D₁ D₂) a : Pol)
      = C a * X Var.wf ^ Xf * X Var.wg ^ Yg
        * (D₁.map fun i => X (Var.S i)).prod * (D₂.map fun i => X (Var.T i)).prod := by
  rw [key, ← monomial_mon Var.S D₁, ← monomial_mon Var.T D₂, X_pow_eq_monomial,
    X_pow_eq_monomial, C_mul_monomial, monomial_mul, monomial_mul, monomial_mul]
  simp

end JSP773.TriC2
