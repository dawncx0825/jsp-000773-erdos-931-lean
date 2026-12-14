import JSP773.TriH0
import JSP773.TriC2Exp

/-!
# The general §5 format: the certificate as a formal expansion (the `hmark` half, step 2)

The general-format counterpart of `JSP773/TriC2Exp.lean` and of the last part of
`JSP773/TriC2Ord.lean`.

`PiG c S T lf lg bnd p q` is the polynomial of `JSP773.TriC2.Pol` that the local expansion of
`x^w · J` at a common marked point of levels `lf = (v_f, R_f, e_f)`, `lg = (v_g, R_g, e_g)` reads as

  `Σ_{X,Y,D₁,D₂} c(X, Y, D₁, D₂; p, q) · ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}`,  `ϖ_f = f − v_f`.

The jet half is **not** rebuilt: `JSP773.TriC2.jpol` and `JSP773.TriC2.coeff_jpol` are
level-independent and are reused verbatim.  Only the function half changes, because the general
row factor `f^{str·a} = (ϖ + v)^{str·a}` is a *signed* binomial expansion where the two-level
`JSP773.TriC2.wpol` has either a single power (centre level, `v = 0`) or the unsigned
`(1 + ϖ)^a` read through `ϖ = f² − 1` (outer levels).

The leaf is `coeff_PiG`: **the coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in `PiG` is
`JSP773.TriH.specCoefG`** — so `marksG_sound` says precisely that the coefficients of weight `< w`
of `PiG` vanish.  `ordGE_JvalG_mark` is then `JSP773.TriC2.ordGE_aeval` applied to `PiG`, exactly as
`JSP773.TriC2.ordGE_Jval_mark` applies it to `Pi`; the levels `X = 0` and `Y = 0` are free here
too, but for a better reason — every level exponent is positive, where the two-level file needs
`1 ≤ c.s`, which the general data violates for even `k`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriD

/-! ## `jetOK` from the general well-formedness check -/

private lemma natSum_eq_sum : ∀ l : List ℕ, natSum l = l.sum
  | [] => by rw [natSum, List.sum_nil]
  | i :: l => by rw [natSum, List.sum_cons, natSum_eq_sum l]

/-- `JSP773.TriC2.monoOK` from `JSP773.TriC3.monoWF`: the general well-formedness check implies the
shape check the jet expansion needs.  (`JSP773.TriC7.certOK_of_wf` cannot be used: it needs
`JSP773.TriC3.certWF3`, whose `1 ≤ c.s` the general data violates.) -/
lemma monoOK_of_monoWF {c : Cert} {j : Jet} {m : Mono}
    (h : monoWF c.w c.o j.u j.v (facN c.w) m = true) : monoOK c j m = true := by
  rw [monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, hc1⟩, hd1⟩, -⟩ := h
  rw [monoOK]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hu, hv⟩, ?_⟩, hc1⟩, hd1⟩
  rw [← natSum_eq_sum, ← natSum_eq_sum]
  exact hw

/-- **The jets of a general-format certificate pass `JSP773.TriC2.jetOK`.** -/
lemma jetOK_of_certWFG {c : Cert} (h : certWFG c = true) : ∀ j ∈ c.jets, jetOK c j = true := by
  rw [certWFG, jetsWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro j hj
  rw [jetOK, List.all_eq_true]
  exact fun m hm => monoOK_of_monoWF (h.2 j hj m hm)

/-- `JSP773.TriC2.monoOK` unpacked.  (A local copy: `JSP773.TriC2.monoOK_spec` lives in
`TriC2Val.lean`, which this file deliberately does not import — nothing analytic happens here.) -/
lemma monoOK_spec' {c : Cert} {j : Jet} {m : Mono} (h : monoOK c j m = true) :
    m.c.length = j.u ∧ m.d.length = j.v ∧ m.c.sum + m.d.sum = c.w ∧
      (∀ i ∈ m.c, 1 ≤ i ∧ i ≤ c.o) ∧ (∀ i ∈ m.d, 1 ≤ i ∧ i ≤ c.o) := by
  rw [monoOK] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma monoOK_of_mem' {c : Cert} {j : Jet} (hj : jetOK c j = true) {m : Mono} (hm : m ∈ j.ms) :
    monoOK c j m = true := by
  rw [jetOK, List.all_eq_true] at hj
  exact hj m hm

/-! ## The general function factor -/

/-- Beyond the declared bound the general row factor vanishes. -/
lemma facIG_eq_zero_of_gt {lev : Int × Int × ℕ} {str Z a bnd : ℕ}
    (ha : lev.2.2 + str * a ≤ bnd) (h : bnd < Z) : facIG lev str Z a = 0 := by
  rw [facIG]
  split
  · rfl
  · rename_i hZ
    rw [binom_eq_choose, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **The general function-factor polynomial** `Σ_{Z ≤ bnd} facIG(Z, a) ϖ^Z`: the expansion of
`ϖ^e (ϖ + v)^{str·a}`. -/
def wpolG (lev : Int × Int × ℕ) (str bound a : ℕ) (v : Var) : Pol :=
  ∑ Z ∈ Finset.range (bound + 1), C (facIG lev str Z a) * X v ^ Z

lemma avoids_wpolG {v w : Var} (h : v ≠ w) (lev : Int × Int × ℕ) (str bound a : ℕ) :
    Avoids w (wpolG lev str bound a v) :=
  avoids_sum fun Z _ => avoids_mul (avoids_C w _) (avoids_pow (avoids_X h) Z)

lemma coeff_wpolG (lev : Int × Int × ℕ) (str bound a Z : ℕ) (v : Var) :
    (wpolG lev str bound a v).coeff (Finsupp.single v Z)
      = if Z < bound + 1 then facIG lev str Z a else 0 := by
  have hterm : ∀ Z' : ℕ, (C (facIG lev str Z' a) * X v ^ Z' : Pol).coeff
      (Finsupp.single v Z) = if Z' = Z then facIG lev str Z' a else 0 := by
    intro Z'
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : Z' = Z
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg]
      intro hc
      exact h (by simpa using congrArg (fun x : Var →₀ ℕ => x v) hc)
  rw [wpolG, coeff_sum]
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

/-! ## The rows of one `k`, and the whole expansion -/

/-- The rows of one `k` with their function factors expanded in `ϖ_f`, `ϖ_g`. -/
def rpolG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd k : ℕ) : Pol :=
  ((c.rows.getD k []).map fun r =>
    C ((r.cp : ℤ) - r.cn) * wpolG lf S.str bnd r.a Var.wf
      * wpolG lg T.str bnd r.b Var.wg).sum

/-- **The general formal local expansion** `x^w J / unit` at the level pair `(lf, lg)` and the
multiplicities `(p, q)`.  The residue powers `R_f^u R_g^v` play the role of
`JSP773.TriC2.lev`. -/
def PiG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd p q : ℕ) : Pol :=
  ∑ k ∈ Finset.range c.jets.length,
    C (lf.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).u * lg.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).v)
      * (rpolG c S T lf lg bnd k * jpol p q (c.jets.getD k ⟨0, 0, []⟩))

lemma avoids_rpolG {v : Var} (h : v ≠ Var.wf ∧ v ≠ Var.wg) (c : Cert) (S T : SideG)
    (lf lg : Int × Int × ℕ) (bnd k : ℕ) : Avoids v (rpolG c S T lf lg bnd k) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨r, -, rfl⟩ := hP
  exact avoids_mul (avoids_mul (avoids_C v _) (avoids_wpolG (Ne.symm h.1) _ _ _ _))
    (avoids_wpolG (Ne.symm h.2) _ _ _ _)

/-! ## The coefficient of one monomial -/

theorem getD_mem_or_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

lemma jetOK_getD' {c : Cert} (hjets : ∀ j ∈ c.jets, jetOK c j = true) (k : ℕ) :
    jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := by
  rcases getD_mem_or_eq c.jets k (⟨0, 0, []⟩ : Jet) with hm | hm
  · exact hjets _ hm
  · rw [hm, jetOK]
    rfl

/-- The coefficient of `ϖ_f^X ϖ_g^Y` in the general row sum of one `k`. -/
lemma coeff_rpolG {c : Cert} {S T : SideG} {lf lg : Int × Int × ℕ} {bnd k : ℕ}
    (hb : ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    (Xf Yg : ℕ) :
    (rpolG c S T lf lg bnd k).coeff (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg)
      = ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
          * facIG lf S.str Xf r.a * facIG lg T.str Yg r.b).sum := by
  rw [rpolG, coeff_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hsplit := coeff_mul_split
    (P := C ((r.cp : ℤ) - r.cn) * wpolG lf S.str bnd r.a Var.wf)
    (Q := wpolG lg T.str bnd r.b Var.wg) (A := fun v => v ≠ Var.wf)
    (fun v hv => avoids_mul (avoids_C v _) (avoids_wpolG (Ne.symm hv) _ _ _ _))
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      exact avoids_wpolG (by simp) _ _ _ _)
    (Finsupp.single Var.wf Xf) (Finsupp.single Var.wg Yg)
    (fun v hv => by rw [Finsupp.single_apply, if_neg (fun hc => hv hc.symm)])
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      rw [Finsupp.single_apply, if_neg (by simp)])
  simp only [Function.comp_apply]
  rw [hsplit, coeff_C_mul, coeff_wpolG, coeff_wpolG]
  have hra := (hb r hr).1
  have hrb := (hb r hr).2
  by_cases hX : Xf < bnd + 1
  · by_cases hY : Yg < bnd + 1
    · rw [if_pos hX, if_pos hY]
    · rw [if_pos hX, if_neg hY, facIG_eq_zero_of_gt hrb (by omega)]
  · rw [if_neg hX, facIG_eq_zero_of_gt hra (by omega)]
    ring

/-- **The leaf**: the coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in the general formal expansion is
the general certificate quantity `specCoefG`. -/
theorem coeff_PiG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hb : ∀ k, ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    (p q Xf Yg : ℕ) (D₁ D₂ : List ℕ) :
    (PiG c S T lf lg bnd p q).coeff (key Xf Yg D₁ D₂)
      = specCoefG c S T lf lg Xf Yg p q D₁ D₂ := by
  rw [PiG, coeff_sum, specCoefG, foldl_add_sum, zero_add, ← sum_range_eq_listSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := jetOK_getD' hjets k
  have hsplit := coeff_mul_split (P := rpolG c S T lf lg bnd k)
    (Q := jpol p q (c.jets.getD k ⟨0, 0, []⟩))
    (A := fun v => v ≠ Var.wf ∧ v ≠ Var.wg)
    (fun v hv => avoids_rpolG hv c S T lf lg bnd k)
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
  rw [coeff_C_mul, key_eq, hsplit, coeff_rpolG (hb k), coeff_jpol hjk, rowAggG,
    foldl_add_sum, zero_add, foldl_add_sum, zero_add]
  ring

/-! ## The variables the expansion uses -/

private lemma avoids_prodL_mem {v : Var} {ctor : ℕ → Var} {a : ℤ} : ∀ (l : List ℕ),
    (∀ i ∈ l, ctor i ≠ v) → Avoids v (prodL ctor a l)
  | [], _ => avoids_one v
  | i :: l, h => by
    rw [prodL, facL]
    exact avoids_mul (avoids_add (avoids_C v _) (avoids_X (h i (by simp))))
      (avoids_prodL_mem l fun j hj => h j (by simp [hj]))

private lemma avoids_jpol_S {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.S i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, hc1, -⟩ := monoOK_spec' (monoOK_of_mem' hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' hi' hc
    have hii : i' = i := injective_S hc
    subst hii
    obtain ⟨h1, h2⟩ := hc1 i' hi'
    omega
  · intro i' _ hc
    exact absurd hc (by simp)

private lemma avoids_jpol_T {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.T i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, -, hd1⟩ := monoOK_spec' (monoOK_of_mem' hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' _ hc
    exact absurd hc (by simp)
  · intro i' hi' hc
    have hii : i' = i := injective_T hc
    subst hii
    obtain ⟨h1, h2⟩ := hd1 i' hi'
    omega

lemma avoids_PiG_S (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ} (hi : i = 0 ∨ c.o < i) (p q : ℕ) :
    Avoids (Var.S i) (PiG c S T lf lg bnd p q) := by
  rw [PiG]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpolG ⟨by simp, by simp⟩ c S T lf lg bnd k
  · exact avoids_jpol_S hi (jetOK_getD' hjets k) p q

lemma avoids_PiG_T (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ} (hi : i = 0 ∨ c.o < i) (p q : ℕ) :
    Avoids (Var.T i) (PiG c S T lf lg bnd p q) := by
  rw [PiG]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpolG ⟨by simp, by simp⟩ c S T lf lg bnd k
  · exact avoids_jpol_T hi (jetOK_getD' hjets k) p q

#print axioms coeff_PiG

end JSP773.TriH

end
