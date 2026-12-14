import JSP773.TriC2Pol

/-!
# Appendix C (k = ℓ = 3): the certificate as a formal expansion (plan_C §1.4 step 3, task T7)

`Pi c centF centG p q` is the polynomial of `JSP773.TriC2.Pol` that plan_C §1.4 step 3 writes as

  `Σ_{X,Y,D₁,D₂} c(X, Y, D₁, D₂; p, q) · ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}`,

built from the certificate exactly as `JSP773.TriC0.specCoef` reads it: the rows grouped by `k`,
the function factors expanded in `ϖ_f`, `ϖ_g` (`wpol`), each `B_k` expanded in the error terms
(`jpol`), and the level constants `r^{u} h^{v}` pulled out (`lev`).

The leaf is `coeff_Pi`: **the coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in `Pi` is
`specCoef`** — so a certificate run (`JSP773.TriC1.marks_sound`) says precisely that the
coefficients of weight `< w` of `Pi` vanish.  `binom_eq_choose` identifies the certificate's
`binom` with `Nat.choose`, which is what makes `wpol` the binomial expansion of `(1 + ϖ)^a ϖ^A`.
-/

noncomputable section

namespace JSP773.TriC2

open JSP773.TriC0 MvPolynomial

/-! ## Two arithmetic bridges to the certificate code -/

/-- The certificate's `binom` is `Nat.choose`. -/
lemma binom_eq_choose (n : ℕ) : ∀ k : ℕ, binom n k = n.choose k
  | 0 => by simp [binom]
  | k + 1 => by
    rw [binom, List.range_succ, List.foldl_append, ← binom, binom_eq_choose n k]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Outside the range `Z ≤ sBase + aBase + 2w` the row factor vanishes (rows have `a ≤ w`). -/
lemma facI_eq_zero_of_gt {center : Bool} {sBase aBase Z a w : ℕ} (ha : a ≤ w)
    (h : sBase + aBase + 2 * w < Z) : facI center sBase aBase Z a = 0 := by
  rw [facI]
  split
  · rw [if_neg (show ¬((sBase + 2 * a == Z) = true) by simp; omega)]
  · split
    · rfl
    · rw [binom_eq_choose, Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-! ## Sums as lists -/

private lemma getD_mem_or_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

lemma foldl_add_sum {α : Type*} (G : α → ℤ) : ∀ (l : List α) (z : ℤ),
    l.foldl (fun acc x => acc + G x) z = z + (l.map G).sum
  | [], z => by simp
  | x :: l, z => by
    rw [List.foldl_cons, foldl_add_sum G l, List.map_cons, List.sum_cons]
    ring

lemma sum_range_eq_listSum {n : ℕ} (G : ℕ → ℤ) :
    ∑ k ∈ Finset.range n, G k = ((List.range n).map G).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma listSum_mul_left (a : ℤ) {α : Type*} (f : α → ℤ) : ∀ l : List α,
    a * (l.map f).sum = (l.map fun x => a * f x).sum
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add,
      listSum_mul_left a f l]

lemma coeff_listSum (m : Var →₀ ℕ) : ∀ L : List Pol, (L.sum).coeff m = (L.map (·.coeff m)).sum
  | [] => by simp
  | P :: L => by
    rw [List.sum_cons, MvPolynomial.coeff_add, coeff_listSum m L, List.map_cons, List.sum_cons]

/-! ## The pieces of the expansion -/

/-- The level constant `r^u` (`r = 1` outer, `r = −2` centre), as `TriC0.rowAgg` pulls it out. -/
def lev (center : Bool) (u : ℕ) : ℤ := if center then (-2) ^ u else 1

/-- A bound for the level `X`: with `a ≤ w` on every row (part of `certOK`), the factor
`facI` vanishes beyond it. -/
def lbound (c : Cert) : ℕ := c.s + c.t0 + c.A + c.B + 2 * c.w

/-- The expansion of one `B_k` in the error terms: `Σ_m z_m ∏_{i∈c}(p ε_i + S_i) ∏_{i∈d}(q ε_i + T_i)`
(plan_C §1.4 step 1). -/
def jpol (p q : ℕ) (j : Jet) : Pol :=
  (j.ms.map fun m =>
    C ((m.zp : ℤ) - m.zn) * prodL Var.S (p : ℤ) m.c * prodL Var.T (q : ℤ) m.d).sum

/-- The rows of one `k` with their function factors expanded in `ϖ_f`, `ϖ_g`
(plan_C §1.4 step 2). -/
def rpol (c : Cert) (centF centG : Bool) (k : ℕ) : Pol :=
  ((c.rows.getD k []).map fun r =>
    C ((r.cp : ℤ) - r.cn) * wpol centF c.s c.A (lbound c) r.a Var.wf
      * wpol centG c.t0 c.B (lbound c) r.b Var.wg).sum

/-- **The formal local expansion** `x^w J / unit` at the level pair `(r, h)` and multiplicities
`(p, q)` (plan_C §1.4 step 3). -/
def Pi (c : Cert) (centF centG : Bool) (p q : ℕ) : Pol :=
  ∑ k ∈ Finset.range c.jets.length,
    C (lev centF (c.jets.getD k ⟨0, 0, []⟩).u * lev centG (c.jets.getD k ⟨0, 0, []⟩).v)
      * (rpol c centF centG k * jpol p q (c.jets.getD k ⟨0, 0, []⟩))

/-! ## Which variables the pieces use -/

lemma avoids_jpol {v : Var} (h : v = Var.wf ∨ v = Var.wg) (p q : ℕ) (j : Jet) :
    Avoids v (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨m, -, rfl⟩ := hP
  refine avoids_mul (avoids_mul (avoids_C v _) (avoids_prodL ?_ _ _)) (avoids_prodL ?_ _ _)
  · rintro i rfl
    rcases h with h | h <;> exact absurd h (by simp)
  · rintro i rfl
    rcases h with h | h <;> exact absurd h (by simp)

lemma avoids_rpol {v : Var} (h : v ≠ Var.wf ∧ v ≠ Var.wg) (c : Cert) (centF centG : Bool)
    (k : ℕ) : Avoids v (rpol c centF centG k) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨r, -, rfl⟩ := hP
  exact avoids_mul (avoids_mul (avoids_C v _) (avoids_wpol (Ne.symm h.1) _ _ _ _ _))
    (avoids_wpol (Ne.symm h.2) _ _ _ _ _)

/-! ## The coefficient of one monomial -/

lemma key_eq (Xf Yg : ℕ) (D₁ D₂ : List ℕ) :
    key Xf Yg D₁ D₂
      = (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg) + (mon Var.S D₁ + mon Var.T D₂) := by
  rw [key, add_assoc]

/-- The coefficient of `S^{D₁} T^{D₂}` in the expansion of one `B_k`. -/
lemma coeff_jpol {c : Cert} {j : Jet} (hj : jetOK c j = true) (p q : ℕ) (D₁ D₂ : List ℕ) :
    (jpol p q j).coeff (mon Var.S D₁ + mon Var.T D₂)
      = (p : ℤ) ^ (j.u - D₁.length) * (q : ℤ) ^ (j.v - D₂.length)
        * (j.ms.map fun m => ((m.zp : ℤ) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂).sum := by
  rw [jpol, coeff_listSum, List.map_map, listSum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hmo : monoOK c j m = true := by
    rw [jetOK, List.all_eq_true] at hj
    exact hj m hm
  have hc : m.c.length = j.u ∧ m.d.length = j.v := by
    rw [monoOK] at hmo
    simp only [Bool.and_eq_true, beq_iff_eq] at hmo
    exact ⟨hmo.1.1.1.1, hmo.1.1.1.2⟩
  have hsplit := coeff_mul_split (P := C ((m.zp : ℤ) - m.zn) * prodL Var.S (p : ℤ) m.c)
    (Q := prodL Var.T (q : ℤ) m.d) (A := fun v => ∀ i, v ≠ Var.S i)
    (fun v hv => avoids_mul (avoids_C v _) (avoids_prodL (fun i hi => hv i hi.symm) _ _))
    (fun v hv => by
      push_neg at hv
      obtain ⟨i, rfl⟩ := hv
      exact avoids_prodL (fun j => by simp) _ _)
    (mon Var.S D₁) (mon Var.T D₂)
    (fun v hv => mon_apply_of_ne (fun i hi => hv i hi.symm) D₁)
    (fun v hv => by
      push_neg at hv
      obtain ⟨i, rfl⟩ := hv
      exact mon_apply_of_ne (fun j => by simp) D₂)
  simp only [Function.comp_apply]
  rw [hsplit, coeff_C_mul, coeff_prodL injective_S, coeff_prodL injective_T, hc.1, hc.2]
  ring

/-- The coefficient of `ϖ_f^X ϖ_g^Y` in the row sum of one `k`. -/
lemma coeff_rpol {c : Cert} {k : ℕ} (hrow : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w)
    (centF centG : Bool) (Xf Yg : ℕ) :
    (rpol c centF centG k).coeff (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg)
      = ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
          * facI centF c.s c.A Xf r.a * facI centG c.t0 c.B Yg r.b).sum := by
  rw [rpol, coeff_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hsplit := coeff_mul_split
    (P := C ((r.cp : ℤ) - r.cn) * wpol centF c.s c.A (lbound c) r.a Var.wf)
    (Q := wpol centG c.t0 c.B (lbound c) r.b Var.wg) (A := fun v => v ≠ Var.wf)
    (fun v hv => avoids_mul (avoids_C v _) (avoids_wpol (Ne.symm hv) _ _ _ _ _))
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      exact avoids_wpol (by simp) _ _ _ _ _)
    (Finsupp.single Var.wf Xf) (Finsupp.single Var.wg Yg)
    (fun v hv => by rw [Finsupp.single_apply, if_neg (fun hc => hv hc.symm)])
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      rw [Finsupp.single_apply, if_neg (by simp)])
  simp only [Function.comp_apply]
  rw [hsplit, coeff_C_mul, coeff_wpol, coeff_wpol]
  have hra := (hrow r hr).1
  have hrb := (hrow r hr).2
  by_cases hX : Xf < lbound c + 1
  · by_cases hY : Yg < lbound c + 1
    · rw [if_pos hX, if_pos hY]
    · rw [if_pos hX, if_neg hY,
        facI_eq_zero_of_gt (center := centG) (w := c.w) hrb (by rw [lbound] at hY; omega)]
  · rw [if_neg hX, facI_eq_zero_of_gt (center := centF) (w := c.w) hra
      (by rw [lbound] at hX; omega)]
    ring

/-- `TriC0.rowAgg`, with the row fold written as a list sum and the level constants named. -/
lemma rowAgg_eq (c : Cert) (centF centG : Bool) (Xf Yg k : ℕ) :
    rowAgg c centF centG Xf Yg k
      = ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
            * facI centF c.s c.A Xf r.a * facI centG c.t0 c.B Yg r.b).sum
          * lev centF (c.jets.getD k ⟨0, 0, []⟩).u
          * lev centG (c.jets.getD k ⟨0, 0, []⟩).v := by
  rw [rowAgg]
  simp only [facI, lev]
  rw [foldl_add_sum]
  ring

/-- **The leaf of task T7**: the coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in the formal
expansion is the certificate quantity `specCoef`. -/
theorem coeff_Pi (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hrows : ∀ rs ∈ c.rows, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w)
    (centF centG : Bool) (p q Xf Yg : ℕ) (D₁ D₂ : List ℕ) :
    (Pi c centF centG p q).coeff (key Xf Yg D₁ D₂) = specCoef c centF centG Xf Yg p q D₁ D₂ := by
  rw [Pi, coeff_sum, specCoef, foldl_add_sum, zero_add, ← sum_range_eq_listSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkk : k < c.jets.length := Finset.mem_range.1 hk
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := by
    rcases getD_mem_or_eq c.jets k ⟨0, 0, []⟩ with h | h
    · exact hjets _ h
    · rw [h, jetOK]
      rfl
  have hrk : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w := by
    intro r hr
    rcases getD_mem_or_eq c.rows k ([] : List Row) with h | h
    · exact hrows _ h r hr
    · rw [h] at hr
      exact absurd hr (by simp)
  have hsplit := coeff_mul_split (P := rpol c centF centG k)
    (Q := jpol p q (c.jets.getD k ⟨0, 0, []⟩))
    (A := fun v => v ≠ Var.wf ∧ v ≠ Var.wg)
    (fun v hv => avoids_rpol hv c centF centG k)
    (fun v hv => by
      rw [not_and_or] at hv
      rcases hv with hv | hv
      · exact avoids_jpol (Or.inl (by simpa using hv)) _ _ _
      · exact avoids_jpol (Or.inr (by simpa using hv)) _ _ _)
    (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg) (mon Var.S D₁ + mon Var.T D₂)
    (fun v hv => by
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
        if_neg (fun hc => hv.1 hc.symm), if_neg (fun hc => hv.2 hc.symm)]
      rfl)
    (fun v hv => by
      rw [not_and_or] at hv
      rw [Finsupp.add_apply]
      rcases hv with hv | hv
      · have : v = Var.wf := by simpa using hv
        subst this
        rw [mon_apply_of_ne (fun i => by simp), mon_apply_of_ne (fun i => by simp)]
      · have : v = Var.wg := by simpa using hv
        subst this
        rw [mon_apply_of_ne (fun i => by simp), mon_apply_of_ne (fun i => by simp)])
  rw [coeff_C_mul, key_eq, hsplit, coeff_rpol hrk, coeff_jpol hjk, rowAgg_eq, foldl_add_sum,
    zero_add]
  ring

end JSP773.TriC2
