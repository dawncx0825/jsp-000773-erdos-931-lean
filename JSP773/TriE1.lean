import JSP773.TriE0
import JSP773.TriD3

/-!
# The order bookkeeping of the general-format differential `JvalG` (the order/exclusion half, step 2)

The general-format counterpart of `JSP773/TriC2Val.lean`: everything about
`JSP773.TriD.JvalG S T c f g` that needs only order bounds on the jets, with the main class
`(I, J)` arbitrary, as in `JSP773/TriD2.lean`.

* `ordGE_preG`, `ordGE_preG_of_mark`, `ordGE_preG_pole`, `infGE_preG_pole` — the prefactor
  `∏_i (f − v_i)^{e_i}`.  `ordGE_preG_of_mark` is where `JSP773.TriC2.ordGE_pre_of_mark`'s
  `1 ≤ s ∧ 1 ≤ A` is replaced by the positivity of **every level exponent**, which
  `JSP773.TriD.sideOK` checks and which an even `k` — with `c.s = 0` — still satisfies.
* `ordGE_JvalG_regular` — **(R)**: at a point where both coordinates and both logarithmic
  derivatives are regular, so is `J`.
* `ordGE_JvalG_lone` — **(L)**: at a lone unmatched marked point the pole order is at most `w − 1`.
* `ordGE_JvalG_pole` — **(Z)**: at a common pole of the coordinates, `ord J ≥ (m·I + n·J) − w`.
* `infGE_JvalG` — the order at infinity, `ord_∞ J ≥ (m·I + n·J) + w`.

The last two are the general-format analogues of `JSP773.TriC2.ordGE_Jval_pole` / `infGE_Jval` and
of `JSP773.TriD.ordGE_Jval_pole_gen` / `infGE_Jval_gen`; they take `JSP773.TriD.SlackG`, the slack
hypothesis of the general row classes, in place of `SlackOK` / `SlackOKG`, and they need neither
`certOK` nor `1 ≤ c.s` — only `certWFG` and `sideOK`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriE

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## List products -/

private lemma getD_mem_or_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

private lemma sum_map_const' {α : Type*} (c : ℤ) : ∀ L : List α,
    (L.map (fun _ => c)).sum = (L.length : ℤ) * c
  | [] => by simp
  | _ :: L => by
    have ih := sum_map_const' c L
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private lemma sum_map_mul_const {α : Type*} (w : α → ℕ) (c : ℤ) : ∀ L : List α,
    (L.map (fun x => ((w x : ℕ) : ℤ) * c)).sum = (((L.map w).sum : ℕ) : ℤ) * c
  | [] => by simp
  | x :: L => by
    have ih := sum_map_mul_const w c L
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

private lemma ordGE_prodMap {α : Type*} {τ : 𝕜} (b : α → ℤ) (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.OrdGE τ (b x) (h x)) →
      RF.OrdGE τ ((L.map b).sum) ((L.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero])
  | x :: L, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb x (by simp)).mul (ordGE_prodMap b h L fun y hy => hb y (by simp [hy]))

private lemma infGE_prodMap {α : Type*} (b : α → ℤ) (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.InfGE (b x) (h x)) →
      RF.InfGE ((L.map b).sum) ((L.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
      simp)
  | x :: L, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb x (by simp)).mul (infGE_prodMap b h L fun y hy => hb y (by simp [hy]))

private lemma ordGE_prodMap_zero {α : Type*} {τ : 𝕜} (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.OrdGE τ 0 (h x)) → RF.OrdGE τ 0 ((L.map h).prod) := by
  intro L hL
  have := ordGE_prodMap (fun _ => (0 : ℤ)) h L hL
  rwa [sum_map_const', mul_zero] at this

private lemma ordGE_prodMap_one {α : Type*} {τ : 𝕜} (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.OrdGE τ 0 (h x)) → ∀ x₀ ∈ L, RF.OrdGE τ 1 (h x₀) →
      RF.OrdGE τ 1 ((L.map h).prod) := by
  intro L
  induction L with
  | nil => intro _ x₀ hx₀ _; simp at hx₀
  | cons y L ih =>
    intro hL x₀ hx₀ h₀
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 hx₀ with rfl | hx'
    · exact (h₀.mul (ordGE_prodMap_zero h L fun z hz => hL z (by simp [hz]))).mono (by omega)
    · exact ((hL y (by simp)).mul (ih (fun z hz => hL z (by simp [hz])) x₀ hx' h₀)).mono (by omega)

private lemma exists_pos_of_sum_pos : ∀ (L : List ℤ), 0 < L.sum → ∃ x ∈ L, 0 < x := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons y L ih =>
    intro h
    rw [List.sum_cons] at h
    rcases lt_or_ge 0 y with hy | hy
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨x, hx, hxp⟩ := ih (by omega)
      exact ⟨x, by simp [hx], hxp⟩

/-! ## The prefactor `∏_i (f − v_i)^{e_i}` -/

/-- Where the coordinate is regular, so is the prefactor. -/
theorem ordGE_preG {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) :
    RF.OrdGE τ 0 (preG S f) := by
  rw [preG]
  refine ordGE_prodMap_zero _ S.levs fun l _ => ?_
  have h1 : RF.OrdGE τ 0 (f - ((l.1 : Int) : RatFunc 𝕜)) := hf.sub (ordGE_intCast τ l.1)
  simpa using h1.pow l.2.2

/-- **At a marked point the prefactor has a zero.**  The general-format
`JSP773.TriC2.ordGE_pre_of_mark`: what `1 ≤ s ∧ 1 ≤ A` does there is done here by the positivity
of every *level* exponent, which `JSP773.TriD.sideOK` checks and which the general data satisfies
also for even `k`, where `c.s = 0`. -/
theorem ordGE_preG_of_mark {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hmark : IsMarkS S f τ) : RF.OrdGE τ 1 (preG S f) := by
  obtain ⟨-, -, -, -, hexp, -, -⟩ := sideOK_spec hS
  rw [IsMarkS, ordAt_denG hne] at hmark
  obtain ⟨x, hx, hxp⟩ := exists_pos_of_sum_pos _ hmark
  rw [List.mem_map] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  rw [levVR, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  have he : 1 ≤ l0.2.2 := hexp l0.2.2 (List.mem_map.2 ⟨l0, hl0, rfl⟩)
  rw [preG]
  refine ordGE_prodMap_one _ S.levs (fun l _ => ?_) l0 hl0 ?_
  · have h1 : RF.OrdGE τ 0 (f - ((l.1 : Int) : RatFunc 𝕜)) := hf.sub (ordGE_intCast τ l.1)
    simpa using h1.pow l.2.2
  · have h1 : RF.OrdGE τ 1 (f - ((l0.1 : Int) : RatFunc 𝕜)) := Or.inr hxp
    refine (h1.pow l0.2.2).mono ?_
    have : (1 : ℤ) ≤ (l0.2.2 : ℤ) := by exact_mod_cast he
    omega

/-- At a pole of order `m` the prefactor has a pole of order `m·pre`. -/
theorem ordGE_preG_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ}
    (hf : RF.OrdGE τ (-(m : ℤ)) f) : RF.OrdGE τ (-(m : ℤ) * S.pre) (preG S f) := by
  obtain ⟨-, -, -, hpre, -, -, -⟩ := sideOK_spec hS
  have hstep : ∀ l ∈ S.levs,
      RF.OrdGE τ (((l.2.2 : ℕ) : ℤ) * (-(m : ℤ))) ((f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) := by
    intro l _
    have h1 : RF.OrdGE τ (-(m : ℤ)) (f - ((l.1 : Int) : RatFunc 𝕜)) :=
      hf.sub ((ordGE_intCast τ l.1).mono (by omega))
    exact h1.pow l.2.2
  have := ordGE_prodMap (fun l => ((l.2.2 : ℕ) : ℤ) * (-(m : ℤ)))
    (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) S.levs hstep
  rw [sum_map_mul_const] at this
  rw [preG]
  refine this.mono (le_of_eq ?_)
  rw [show ((S.levs.map (fun l => l.2.2)).sum : ℕ) = natSum (levExp S) from by
      rw [natSum_eq, levExp]]
  rw [hpre]
  ring

/-- At a pole of order `m` at infinity the prefactor has a pole of order `m·pre`. -/
theorem infGE_preG_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m : ℕ}
    (hf : RF.InfGE (-(m : ℤ)) f) : RF.InfGE (-(m : ℤ) * S.pre) (preG S f) := by
  obtain ⟨-, -, -, hpre, -, -, -⟩ := sideOK_spec hS
  have hstep : ∀ l ∈ S.levs,
      RF.InfGE (((l.2.2 : ℕ) : ℤ) * (-(m : ℤ))) ((f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) := by
    intro l _
    have h1 : RF.InfGE (-(m : ℤ)) (f - ((l.1 : Int) : RatFunc 𝕜)) :=
      hf.sub ((infGE_intCast l.1).mono (by omega))
    exact h1.pow l.2.2
  have := infGE_prodMap (fun l => ((l.2.2 : ℕ) : ℤ) * (-(m : ℤ)))
    (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) S.levs hstep
  rw [sum_map_mul_const] at this
  rw [preG]
  refine this.mono (le_of_eq ?_)
  rw [show ((S.levs.map (fun l => l.2.2)).sum : ℕ) = natSum (levExp S) from by
      rw [natSum_eq, levExp]]
  rw [hpre]
  ring

/-! ## The well-formedness of the jets, at the default -/

/-- The monomials of the `k`-th group are well formed, the default jet included (it has none). -/
lemma monoWF_getD {c : Cert} (hwf : certWFG c = true) (k : ℕ) :
    ∀ mm ∈ (c.jets.getD k ⟨0, 0, []⟩).ms,
      monoWF c.w c.o (c.jets.getD k ⟨0, 0, []⟩).u (c.jets.getD k ⟨0, 0, []⟩).v (facN c.w) mm
        = true := by
  obtain ⟨-, -, -, hjets⟩ := certWFG_spec hwf
  rcases getD_mem_or_eq c.jets k (⟨0, 0, []⟩ : Jet) with hm | hm
  · exact hjets _ hm
  · rw [hm]
    intro mm hmm
    simp at hmm

/-! ## The row sum and the jet sum -/

/-- Where both coordinates are regular, so is a row sum. -/
lemma ordGE_rowSumG (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (rs : List Row) : RF.OrdGE τ 0 (rowSumG S T f g rs) := by
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨r, -, rfl⟩ := hx
  have hfa : RF.OrdGE τ 0 (f ^ (S.str * r.a)) := by simpa using hf.pow (S.str * r.a)
  have hgb : RF.OrdGE τ 0 (g ^ (T.str * r.b)) := by simpa using hg.pow (T.str * r.b)
  have h1 : RF.OrdGE τ 0 ((((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (S.str * r.a)) := by
    simpa using (ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul hfa
  simpa using h1.mul hgb

/-- Where both logarithmic derivatives are regular, so is a jet sum. -/
lemma ordGE_jetSumG_regular (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hef : RF.OrdGE τ 0 (ellG S f)) (heg : RF.OrdGE τ 0 (ellG T g)) (j : Jet) :
    RF.OrdGE τ 0 (jetSumG S T f g j) := by
  have hjf : ∀ i, RF.OrdGE τ 0 (jetG S f i) := fun i => jetG_regular hef i
  have hjg : ∀ i, RF.OrdGE τ 0 (jetG T g i) := fun i => jetG_regular heg i
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, -, rfl⟩ := hx
  rw [jetMonoG]
  have h1 : RF.OrdGE τ 0 ((((mm.zp : ℤ) - mm.zn : ℤ) : RatFunc 𝕜)
      * (mm.c.map (jetG S f)).prod) := by
    have := (ordGE_intCast τ ((mm.zp : ℤ) - mm.zn)).mul
      (ordGE_prodMap_zero (jetG S f) mm.c fun i _ => hjf i)
    simpa using this
  have h2 : RF.OrdGE τ 0 ((mm.d.map (jetG T g)).prod) :=
    ordGE_prodMap_zero (jetG T g) mm.d fun i _ => hjg i
  simpa using h1.mul h2

/-- At a lone unmatched point every `B_k` has a pole of order at most `w`. -/
lemma ordGE_jetSumG_lone (c : Cert) (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hef : RF.OrdGE τ (-1) (ellG S f)) (heg : RF.OrdGE τ (-1) (ellG T g)) {j : Jet}
    (hj : ∀ mm ∈ j.ms, monoWF c.w c.o j.u j.v (facN c.w) mm = true) :
    RF.OrdGE τ (-(c.w : ℤ)) (jetSumG S T f g j) := by
  have hjet : ∀ (U : SideG) (h : RatFunc 𝕜), RF.OrdGE τ (-1) (ellG U h) → ∀ (i : ℕ), 1 ≤ i →
      RF.OrdGE τ (-(i : ℤ)) (jetG U h i) := by
    intro U h hh i hi
    refine (jetG_ordGE hh i).mono ?_
    have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by push_cast [Nat.cast_sub hi]; ring
    omega
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec (hj mm hmm)
  obtain ⟨hc1, hd1⟩ := monoWF_labels (hj mm hmm)
  have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.c.map (jetG S f)).prod) :=
    ordGE_listProd' _ _ mm.c fun i hi => hjet S f hef i (hc1 i hi)
  have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.d.map (jetG T g)).prod) :=
    ordGE_listProd' _ _ mm.d fun i hi => hjet T g heg i (hd1 i hi)
  rw [jetMonoG]
  refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
  rw [sum_map_neg, sum_map_neg]
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by
    rw [← natSum_eq, ← natSum_eq]
    exact_mod_cast hwt
  omega

/-- At a common finite pole of the coordinates, every `B_k` vanishes to order
`A_f·m·u + A_g·n·v − w`. -/
lemma ordGE_jetSumG_pole (c : Cert) (S T : SideG) (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ)) {j : Jet}
    (hj : ∀ mm ∈ j.ms, monoWF c.w c.o j.u j.v (facN c.w) mm = true) :
    RF.OrdGE τ ((S.dA : ℤ) * (m : ℤ) * j.u + (T.dA : ℤ) * (n : ℤ) * j.v - (c.w : ℤ))
      (jetSumG S T f g j) := by
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec (hj mm hmm)
  obtain ⟨hc1, hd1⟩ := monoWF_labels (hj mm hmm)
  have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => (S.dA : ℤ) * (m : ℤ) - (i : ℤ))).sum)
      ((mm.c.map (jetG S f)).prod) :=
    ordGE_listProd' _ _ mm.c fun i hi => jetG_ordGE_pole hS hm (hc1 i hi) hf
  have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => (T.dA : ℤ) * (n : ℤ) - (i : ℤ))).sum)
      ((mm.d.map (jetG T g)).prod) :=
    ordGE_listProd' _ _ mm.d fun i hi => jetG_ordGE_pole hT hn (hd1 i hi) hg
  rw [jetMonoG]
  refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
  rw [sum_map_const_sub, sum_map_const_sub]
  have hcu' : (mm.c.length : ℤ) = (j.u : ℤ) := by exact_mod_cast hcu
  have hdv' : (mm.d.length : ℤ) = (j.v : ℤ) := by exact_mod_cast hdv
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by
    rw [← natSum_eq, ← natSum_eq]
    exact_mod_cast hwt
  rw [hcu', hdv']
  omega

/-- At a pole at infinity every `B_k` vanishes to order `A_f·m·u + A_g·n·v + w`. -/
lemma infGE_jetSumG (c : Cert) (S T : SideG) (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) {j : Jet}
    (hj : ∀ mm ∈ j.ms, monoWF c.w c.o j.u j.v (facN c.w) mm = true) :
    RF.InfGE ((S.dA : ℤ) * (m : ℤ) * j.u + (T.dA : ℤ) * (n : ℤ) * j.v + (c.w : ℤ))
      (jetSumG S T f g j) := by
  refine JSP773.TriC2.infGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec (hj mm hmm)
  obtain ⟨hc1, hd1⟩ := monoWF_labels (hj mm hmm)
  have h1 : RF.InfGE ((mm.c.map (fun (i : ℕ) => (S.dA : ℤ) * (m : ℤ) + (i : ℤ))).sum)
      ((mm.c.map (jetG S f)).prod) :=
    infGE_listProd' _ _ mm.c fun i hi => jetG_infGE hS hm (hc1 i hi) hf
  have h2 : RF.InfGE ((mm.d.map (fun (i : ℕ) => (T.dA : ℤ) * (n : ℤ) + (i : ℤ))).sum)
      ((mm.d.map (jetG T g)).prod) :=
    infGE_listProd' _ _ mm.d fun i hi => jetG_infGE hT hn (hd1 i hi) hg
  rw [jetMonoG]
  refine (((infGE_intCast _).mul h1).mul h2).mono ?_
  rw [sum_map_const_add, sum_map_const_add]
  have hcu' : (mm.c.length : ℤ) = (j.u : ℤ) := by exact_mod_cast hcu
  have hdv' : (mm.d.length : ℤ) = (j.v : ℤ) := by exact_mod_cast hdv
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by
    rw [← natSum_eq, ← natSum_eq]
    exact_mod_cast hwt
  rw [hcu', hdv']
  omega

/-! ## (R): regularity away from the marked points -/

/-- **(R)**: where both coordinates and both logarithmic derivatives are regular, so is `J`. -/
theorem ordGE_JvalG_regular (c : Cert) (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g) (hef : RF.OrdGE τ 0 (ellG S f))
    (heg : RF.OrdGE τ 0 (ellG T g)) : RF.OrdGE τ 0 (JvalG S T c f g) := by
  rw [JvalG]
  have hsum : RF.OrdGE τ 0 (∑ k ∈ Finset.range c.jets.length,
      rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (ordGE_rowSumG S T hf hg _).mul (ordGE_jetSumG_regular S T hef heg _)
  have hpre : RF.OrdGE τ 0 (preG S f * preG T g) := by
    simpa using (ordGE_preG (S := S) hf).mul (ordGE_preG (S := T) hg)
  simpa using hpre.mul hsum

/-! ## (L): a lone unmatched marked point -/

/-- **(L)**: at a point where both logarithmic derivatives have at worst a simple pole and one of
the two prefactors has a zero — i.e. at a marked point of `f` or of `g`, matched or not — `J` has a
pole of order at most `w − 1`.  Symmetric in `f` and `g`. -/
theorem ordGE_JvalG_lone (c : Cert) (S T : SideG) (hwf : certWFG c = true) {f g : RatFunc 𝕜}
    {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hef : RF.OrdGE τ (-1) (ellG S f)) (heg : RF.OrdGE τ (-1) (ellG T g))
    (hpre : RF.OrdGE τ 1 (preG S f) ∨ RF.OrdGE τ 1 (preG T g)) :
    RF.OrdGE τ (1 - (c.w : ℤ)) (JvalG S T c f g) := by
  have hpre1 : RF.OrdGE τ 1 (preG S f * preG T g) := by
    rcases hpre with h | h
    · simpa using h.mul (ordGE_preG (S := T) hg)
    · simpa using (ordGE_preG (S := S) hf).mul h
  have hsum : RF.OrdGE τ (-(c.w : ℤ)) (∑ k ∈ Finset.range c.jets.length,
      rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (ordGE_rowSumG S T hf hg _).mul
      (ordGE_jetSumG_lone c S T hef heg (monoWF_getD hwf k))
  rw [JvalG]
  exact (hpre1.mul hsum).mono (by omega)

/-! ## (Z) and infinity: the pole bookkeeping with an arbitrary main class -/

/-- **(Z)**: at a common pole of the coordinates, `ord J ≥ (m·I + n·J) − w`.  The general-format
analogue of `JSP773.TriC2.ordGE_Jval_pole` and of `JSP773.TriD.ordGE_Jval_pole_gen`. -/
theorem ordGE_JvalG_pole (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) :
    RF.OrdGE τ ((m : ℤ) * I + (n : ℤ) * J - (c.w : ℤ)) (JvalG S T c f g) := by
  have hfo : RF.OrdGE τ (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.OrdGE τ (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hpre : RF.OrdGE τ (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre) (preG S f * preG T g) :=
    (ordGE_preG_pole hS hfo).mul (ordGE_preG_pole hT hgo)
  have hsum : RF.OrdGE τ (((m : ℤ) * I + (n : ℤ) * J - (c.w : ℤ))
      - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
      (∑ k ∈ Finset.range c.jets.length,
        rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    have hjsum := ordGE_jetSumG_pole c S T hS hT hm hn hf hg (monoWF_getD hwf k)
    have hrsum : RF.OrdGE τ ((((m : ℤ) * I + (n : ℤ) * J - (c.w : ℤ))
        - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
        - ((S.dA : ℤ) * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + (T.dA : ℤ) * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) - (c.w : ℤ)))
        (rowSumG S T f g (c.rows.getD k [])) := by
      refine ordGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [sideI, sideI] at hsl
      refine (((ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul (hfo.pow (S.str * r.a))).mul
        (hgo.pow (T.str * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [JvalG]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

/-- **The order at infinity**: `ord_∞ J ≥ (m·I + n·J) + w`.  The general-format analogue of
`JSP773.TriC2.infGE_Jval` and of `JSP773.TriD.infGE_Jval_gen`. -/
theorem infGE_JvalG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) :
    RF.InfGE ((m : ℤ) * I + (n : ℤ) * J + (c.w : ℤ)) (JvalG S T c f g) := by
  have hfo : RF.InfGE (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.InfGE (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hpre : RF.InfGE (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre) (preG S f * preG T g) :=
    (infGE_preG_pole hS hfo).mul (infGE_preG_pole hT hgo)
  have hsum : RF.InfGE (((m : ℤ) * I + (n : ℤ) * J + (c.w : ℤ))
      - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
      (∑ k ∈ Finset.range c.jets.length,
        rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.InfGE.sum fun k _ => ?_
    have hjsum := infGE_jetSumG c S T hS hT hm hn hf hg (monoWF_getD hwf k)
    have hrsum : RF.InfGE ((((m : ℤ) * I + (n : ℤ) * J + (c.w : ℤ))
        - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
        - ((S.dA : ℤ) * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + (T.dA : ℤ) * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) + (c.w : ℤ)))
        (rowSumG S T f g (c.rows.getD k [])) := by
      refine JSP773.TriC2.infGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [sideI, sideI] at hsl
      refine (((infGE_intCast ((r.cp : ℤ) - r.cn)).mul (hfo.pow (S.str * r.a))).mul
        (hgo.pow (T.str * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [JvalG]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

#print axioms ordGE_preG_of_mark
#print axioms ordGE_JvalG_regular
#print axioms ordGE_JvalG_lone
#print axioms ordGE_JvalG_pole
#print axioms infGE_JvalG

end JSP773.TriE

end
