import JSP773.TriC2Jet
import JSP773.TriC2Chk

/-!
# Appendix C (k = ℓ = 3): the differential `J` and its order bookkeeping (tasks T6, T10)

`Jval c f g` is the rational function

  `J = f^s g^{t₀} (f²−1)^A (g²−1)^B · Σ_{(a,b,k)} C_{abk} f^{2a} g^{2b} B_k(F, G)`

of plan_C §1.2, read off the certificate `c : JSP773.TriC0.Cert` exactly as
`JSP773.TriC0.specCoef` reads it (rows grouped by `k`, aligned with the jet list).

This file proves everything about `J` that needs only *order bounds* on the jets:

* `ordGE_Jval_regular` — **(R)** of plan_C §2.3: at a point where `f`, `g` and both logarithmic
  derivatives are regular, `J` is regular (plan_C §1.5, second bullet);
* `ordGE_Jval_lone` — **(L)**: at a lone unmatched marked point the pole order is at most `w − 1`
  (plan_C §1.5, first bullet: the prefactor supplies the zero, which is where `1 ≤ s, A` is used);
* `ordGE_Jval_zero` — **(Z)**: at the second pole of a Laurent coordinate,
  `ord_0 J ≥ (n − m) − w` (plan_C §1.6, last bullet);
* `infGE_Jval` — the order at infinity, `ord_∞ J ≥ (n − m) + w` (plan_C §1.6).

The last two need the *slack* inequality `n − m ≤ m·I + n·J′` on every row, which is task T11 and
is taken here as the hypothesis `SlackOK`; the **leading coefficient** at infinity (task T12) and
the non-vanishing of `P(ρ)` (task T13) are not treated here — the assembly takes `J ≠ 0` as a
hypothesis.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC2

open Polynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma getD_mem_or_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

/-! ## Order bounds for lists -/

lemma ordGE_listSum {τ : 𝕜} {a : ℤ} : ∀ {L : List (RatFunc 𝕜)},
    (∀ x ∈ L, RF.OrdGE τ a x) → RF.OrdGE τ a L.sum
  | [], _ => Or.inl (by simp)
  | x :: L, h => by
    rw [List.sum_cons]
    exact (h x (by simp)).add (ordGE_listSum fun y hy => h y (by simp [hy]))

lemma infGE_listSum {a : ℤ} : ∀ {L : List (RatFunc 𝕜)},
    (∀ x ∈ L, RF.InfGE a x) → RF.InfGE a L.sum
  | [], _ => Or.inl (by simp)
  | x :: L, h => by
    rw [List.sum_cons]
    exact (h x (by simp)).add (infGE_listSum fun y hy => h y (by simp [hy]))

lemma ordGE_listProd {τ : 𝕜} (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜)
    (hb : ∀ i, RF.OrdGE τ (b i) (h i)) : ∀ l : List ℕ,
    RF.OrdGE τ ((l.map b).sum) ((l.map h).prod)
  | [] => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
      rw [h1, RF.ordAt_C τ one_ne_zero])
  | i :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i).mul (ordGE_listProd b h hb l)

lemma infGE_listProd (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜)
    (hb : ∀ i, RF.InfGE (b i) (h i)) : ∀ l : List ℕ,
    RF.InfGE ((l.map b).sum) ((l.map h).prod)
  | [] => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
      rw [h1, RF.ordInf_ofPoly]
      simp)
  | i :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i).mul (infGE_listProd b h hb l)

/-- Product version with the bound required only on the members of the list. -/
lemma ordGE_listProd' {τ : 𝕜} (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜) : ∀ (l : List ℕ),
    (∀ i ∈ l, RF.OrdGE τ (b i) (h i)) → RF.OrdGE τ ((l.map b).sum) ((l.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
      rw [h1, RF.ordAt_C τ one_ne_zero])
  | i :: l, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i (by simp)).mul (ordGE_listProd' b h l fun j hj => hb j (by simp [hj]))

/-- Product version at infinity with the bound required only on the members of the list. -/
lemma infGE_listProd' (b : ℕ → ℤ) (h : ℕ → RatFunc 𝕜) : ∀ (l : List ℕ),
    (∀ i ∈ l, RF.InfGE (b i) (h i)) → RF.InfGE ((l.map b).sum) ((l.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      have h1 : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
      rw [h1, RF.ordInf_ofPoly]
      simp)
  | i :: l, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb i (by simp)).mul (infGE_listProd' b h l fun j hj => hb j (by simp [hj]))

lemma sum_map_const_sub (A : ℤ) : ∀ l : List ℕ,
    (l.map (fun (i : ℕ) => A - (i : ℤ))).sum = A * l.length - (l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_const_sub A l
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

lemma sum_map_const_add (A : ℤ) : ∀ l : List ℕ,
    (l.map (fun (i : ℕ) => A + (i : ℤ))).sum = A * l.length + (l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_const_add A l
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

lemma sum_map_neg : ∀ l : List ℕ, (l.map (fun (i : ℕ) => -(i : ℤ))).sum = -(l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_neg l
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

/-! ## Constants -/

lemma ordGE_intCast (τ : 𝕜) (z : ℤ) : RF.OrdGE τ 0 ((z : ℤ) : RatFunc 𝕜) := by
  rw [← map_intCast (RatFunc.C (K := 𝕜)) z]
  exact RF.OrdGE.C τ _

lemma infGE_intCast (z : ℤ) : RF.InfGE 0 ((z : ℤ) : RatFunc 𝕜) := by
  rcases eq_or_ne ((z : ℤ) : RatFunc 𝕜) 0 with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have hrep : ((z : ℤ) : RatFunc 𝕜) = RF.ofPoly ((z : ℤ) : 𝕜[X]) :=
      (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) z).symm
    have hdeg : ((z : ℤ) : 𝕜[X]).natDegree = 0 := by
      rw [show ((z : ℤ) : 𝕜[X]) = Polynomial.C ((z : ℤ) : 𝕜) from (map_intCast _ z).symm,
        Polynomial.natDegree_C]
    rw [hrep, RF.ordInf_ofPoly, hdeg]
    simp

/-! ## The differential -/

/-- One monomial `z ∏_{i ∈ c} F_i ∏_{i ∈ d} G_i` of `B_k`, evaluated. -/
def jetMono (f g : RatFunc 𝕜) (m : Mono) : RatFunc 𝕜 :=
  (((m.zp : ℤ) - m.zn : ℤ) : RatFunc 𝕜) * (m.c.map (jet f)).prod * (m.d.map (jet g)).prod

/-- `B_k(F, G)`, evaluated. -/
def jetSum (f g : RatFunc 𝕜) (j : Jet) : RatFunc 𝕜 := (j.ms.map (jetMono f g)).sum

/-- `Σ_{(a,b) of this k} C_{abk} f^{2a} g^{2b}`. -/
def rowSum (f g : RatFunc 𝕜) (rs : List Row) : RatFunc 𝕜 :=
  (rs.map fun r =>
    (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)).sum

/-- **The differential `J` of plan_C §1.2**, read off a certificate. -/
def Jval (c : Cert) (f g : RatFunc 𝕜) : RatFunc 𝕜 :=
  f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B *
    ∑ k ∈ Finset.range c.jets.length,
      rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)

/-- `I = 2u − 2a − s − 2A` (plan_C §1.6). -/
def Iv (c : Cert) (u a : ℕ) : ℤ := 2 * (u : ℤ) - 2 * (a : ℤ) - (c.s : ℤ) - 2 * (c.A : ℤ)

/-- `J′ = 2v − 2b − t₀ − 2B` (plan_C §1.6). -/
def Jv (c : Cert) (v b : ℕ) : ℤ := 2 * (v : ℤ) - 2 * (b : ℤ) - (c.t0 : ℤ) - 2 * (c.B : ℤ)

/-- **The slack inequality** of plan_C §1.6 (`infinity`), task T11: every row has
`n − m ≤ m I + n J′`.  Taken as a hypothesis here. -/
def SlackOK (c : Cert) (m n : ℕ) : Prop :=
  ∀ k : ℕ, ∀ r ∈ c.rows.getD k [],
    (n : ℤ) - (m : ℤ) ≤ (m : ℤ) * Iv c (c.jets.getD k ⟨0, 0, []⟩).u r.a
      + (n : ℤ) * Jv c (c.jets.getD k ⟨0, 0, []⟩).v r.b

/-! ## (R): regularity away from the marked points -/

/-- **(R)**: where `f`, `g` and both logarithmic derivatives are regular, so is `J`
(plan_C §1.5, second bullet). -/
theorem ordGE_Jval_regular (c : Cert) {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hef : RF.OrdGE τ 0 (ell f)) (heg : RF.OrdGE τ 0 (ell g)) :
    RF.OrdGE τ 0 (Jval c f g) := by
  have hjf : ∀ i, RF.OrdGE τ 0 (jet f i) := fun i => jet_regular hef i
  have hjg : ∀ i, RF.OrdGE τ 0 (jet g i) := fun i => jet_regular heg i
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by
    simpa using ordGE_intCast τ 1
  have hprod : ∀ (h : ℕ → RatFunc 𝕜), (∀ i, RF.OrdGE τ 0 (h i)) → ∀ l : List ℕ,
      RF.OrdGE τ 0 ((l.map h).prod) := by
    intro h hh l
    have := ordGE_listProd (fun _ => (0 : ℤ)) h hh l
    refine this.mono ?_
    simp
  have hmono : ∀ m : Mono, RF.OrdGE τ 0 (jetMono f g m) := by
    intro m
    rw [jetMono]
    have h1 : RF.OrdGE τ 0 ((((m.zp : ℤ) - m.zn : ℤ) : RatFunc 𝕜) * (m.c.map (jet f)).prod) := by
      simpa using (ordGE_intCast τ ((m.zp : ℤ) - m.zn)).mul (hprod _ hjf m.c)
    simpa using h1.mul (hprod _ hjg m.d)
  have hjs : ∀ j : Jet, RF.OrdGE τ 0 (jetSum f g j) := by
    intro j
    exact ordGE_listSum fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨m, -, rfl⟩ := hx
      exact hmono m
  have hrs : ∀ rs : List Row, RF.OrdGE τ 0 (rowSum f g rs) := by
    intro rs
    refine ordGE_listSum fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    have hfa : RF.OrdGE τ 0 (f ^ (2 * r.a)) := by simpa using hf.pow (2 * r.a)
    have hgb : RF.OrdGE τ 0 (g ^ (2 * r.b)) := by simpa using hg.pow (2 * r.b)
    have h1 : RF.OrdGE τ 0 ((((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a)) := by
      simpa using (ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul hfa
    simpa using h1.mul hgb
  rw [Jval]
  have hsum : RF.OrdGE τ 0 (∑ k ∈ Finset.range c.jets.length,
      rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (hrs _).mul (hjs _)
  have hpre : RF.OrdGE τ 0
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have hf2 : RF.OrdGE τ 0 (f ^ 2) := by simpa using hf.pow 2
    have hg2 : RF.OrdGE τ 0 (g ^ 2) := by simpa using hg.pow 2
    have h1 : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜)) := hf2.sub hone
    have h2 : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜)) := hg2.sub hone
    have hfs : RF.OrdGE τ 0 (f ^ c.s) := by simpa using hf.pow c.s
    have hgt : RF.OrdGE τ 0 (g ^ c.t0) := by simpa using hg.pow c.t0
    have hwA : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜) ^ c.A) := by simpa using h1.pow c.A
    have hwB : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜) ^ c.B) := by simpa using h2.pow c.B
    have h3 : RF.OrdGE τ 0 (f ^ c.s * g ^ c.t0) := by simpa using hfs.mul hgt
    have h4 : RF.OrdGE τ 0 (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A) := by
      simpa using h3.mul hwA
    simpa using h4.mul hwB
  simpa using hpre.mul hsum

/-! ## Unpacking the shape check -/

/-- What `monoOK` says about one monomial of a `B_k`. -/
lemma monoOK_spec {c : Cert} {j : Jet} {m : Mono} (h : monoOK c j m = true) :
    m.c.length = j.u ∧ m.d.length = j.v ∧ m.c.sum + m.d.sum = c.w ∧
      (∀ i ∈ m.c, 1 ≤ i ∧ i ≤ c.o) ∧ (∀ i ∈ m.d, 1 ≤ i ∧ i ≤ c.o) := by
  rw [monoOK] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- What `certOK` says. -/
lemma certOK_spec {c : Cert} (h : certOK c = true) :
    1 ≤ c.s ∧ 1 ≤ c.t0 ∧ 1 ≤ c.A ∧ 1 ≤ c.B ∧ 1 ≤ c.o ∧ 3 ≤ c.w ∧
      c.rows.length = c.jets.length ∧ (∀ j ∈ c.jets, jetOK c j = true) ∧
      (∀ rs ∈ c.rows, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w) := by
  rw [certOK] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The jets of one `k` satisfy `jetOK`, the default jet included. -/
lemma jetOK_getD {c : Cert} (hjets : ∀ j ∈ c.jets, jetOK c j = true) (k : ℕ) :
    jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := by
  rcases getD_mem_or_eq c.jets k (⟨0, 0, []⟩ : Jet) with hm | hm
  · exact hjets _ hm
  · rw [hm, jetOK]
    rfl

lemma monoOK_of_mem {c : Cert} {j : Jet} (hj : jetOK c j = true) {m : Mono} (hm : m ∈ j.ms) :
    monoOK c j m = true := by
  rw [jetOK, List.all_eq_true] at hj
  exact hj m hm

/-! ## (L): a lone unmatched marked point -/

/-- **(L)**: at a point where both logarithmic derivatives have at worst a simple pole and one of
the two prefactor halves has a zero — i.e. at a marked point of `f` or of `g`, matched or not —
`J` has a pole of order at most `w − 1` (plan_C §1.5, first bullet; this is where `1 ≤ s, A`
resp. `1 ≤ t₀, B` enters).  Symmetric in `f` and `g`, so it covers the unmatched point whichever
coordinate is marked there. -/
theorem ordGE_Jval_lone (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hef : RF.OrdGE τ (-1) (ell f)) (heg : RF.OrdGE τ (-1) (ell g))
    (hpre : RF.OrdGE τ 1 (f ^ c.s * (f ^ 2 - 1) ^ c.A) ∨
      RF.OrdGE τ 1 (g ^ c.t0 * (g ^ 2 - 1) ^ c.B)) :
    RF.OrdGE τ (1 - (c.w : ℤ)) (Jval c f g) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hjet : ∀ (h : RatFunc 𝕜), RF.OrdGE τ (-1) (ell h) → ∀ (i : ℕ), 1 ≤ i →
      RF.OrdGE τ (-(i : ℤ)) (jet h i) := by
    intro h hh i hi
    refine (jet_ordGE hh i).mono ?_
    have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by push_cast [Nat.cast_sub hi]; ring
    omega
  -- every monomial of every `B_k` has order at least `-w`
  have hmono : ∀ k : ℕ, ∀ mm ∈ (c.jets.getD k ⟨0, 0, []⟩).ms,
      RF.OrdGE τ (-(c.w : ℤ)) (jetMono f g mm) := by
    intro k mm hmm
    obtain ⟨hcu, hdv, hw, hc1, hd1⟩ :=
      monoOK_spec (monoOK_of_mem (jetOK_getD hjets k) hmm)
    have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.c.map (jet f)).prod) :=
      ordGE_listProd' _ _ mm.c fun i hi => hjet f hef i (hc1 i hi).1
    have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.d.map (jet g)).prod) :=
      ordGE_listProd' _ _ mm.d fun i hi => hjet g heg i (hd1 i hi).1
    rw [jetMono]
    refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
    rw [sum_map_neg, sum_map_neg]
    omega
  have hjs : ∀ k : ℕ, RF.OrdGE τ (-(c.w : ℤ)) (jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    intro k
    refine ordGE_listSum fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨mm, hmm, rfl⟩ := hx
    exact hmono k mm hmm
  have hrs : ∀ rs : List Row, RF.OrdGE τ 0 (rowSum f g rs) := by
    intro rs
    refine ordGE_listSum fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    have hfa : RF.OrdGE τ 0 (f ^ (2 * r.a)) := by simpa using hf.pow (2 * r.a)
    have hgb : RF.OrdGE τ 0 (g ^ (2 * r.b)) := by simpa using hg.pow (2 * r.b)
    have h1 : RF.OrdGE τ 0 ((((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a)) := by
      simpa using (ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul hfa
    simpa using h1.mul hgb
  have hpf0 : RF.OrdGE τ 0 (f ^ c.s * (f ^ 2 - 1) ^ c.A) := by
    have hf2 : RF.OrdGE τ 0 (f ^ 2) := by simpa using hf.pow 2
    have h2 : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜)) := hf2.sub hone
    have hfs : RF.OrdGE τ 0 (f ^ c.s) := by simpa using hf.pow c.s
    have hwA : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜) ^ c.A) := by simpa using h2.pow c.A
    simpa using hfs.mul hwA
  have hpg0 : RF.OrdGE τ 0 (g ^ c.t0 * (g ^ 2 - 1) ^ c.B) := by
    have hg2 : RF.OrdGE τ 0 (g ^ 2) := by simpa using hg.pow 2
    have h2 : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜)) := hg2.sub hone
    have hgt : RF.OrdGE τ 0 (g ^ c.t0) := by simpa using hg.pow c.t0
    have hwB : RF.OrdGE τ 0 ((g ^ 2 - 1 : RatFunc 𝕜) ^ c.B) := by simpa using h2.pow c.B
    simpa using hgt.mul hwB
  have hpre1 : RF.OrdGE τ 1
      ((f ^ c.s * (f ^ 2 - 1) ^ c.A) * (g ^ c.t0 * (g ^ 2 - 1) ^ c.B)) := by
    rcases hpre with h | h
    · simpa using h.mul hpg0
    · simpa using hpf0.mul h
  rw [Jval, show f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B
      = (f ^ c.s * (f ^ 2 - 1) ^ c.A) * (g ^ c.t0 * (g ^ 2 - 1) ^ c.B) from by ring]
  have hsum : RF.OrdGE τ (-(c.w : ℤ)) (∑ k ∈ Finset.range c.jets.length,
      rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (hrs _).mul (hjs k)
  exact (hpre1.mul hsum).mono (by omega)

/-! ## Marked points -/

/-- `τ` is a **marked point** of `f`: `f(τ) ∈ {0, 1, −1}`, written as a vanishing order of
`f (f² − 1)` (plan_C §1.1: the grid is `S = {−1, 0, 1}`). -/
def IsMarkC (f : RatFunc 𝕜) (τ : 𝕜) : Prop := 0 < RF.ordAt τ (f * (f ^ 2 - 1))

/-- At a marked point the prefactor half of `f` has a zero: this needs `1 ≤ s` and `1 ≤ A`
(plan_C §1.8, item 3). -/
lemma ordGE_pre_of_mark (s A : ℕ) (hs : 1 ≤ s) (hA : 1 ≤ A) {f : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0) (hwne : (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0)
    (hmark : IsMarkC f τ) : RF.OrdGE τ 1 (f ^ s * (f ^ 2 - 1) ^ A) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hsplit : RF.ordAt τ (f * (f ^ 2 - 1)) = RF.ordAt τ f + RF.ordAt τ (f ^ 2 - 1) :=
    RF.ordAt_mul τ hfne hwne
  have hf0 : 0 ≤ RF.ordAt τ f := hf.resolve_left hfne
  have hw0 : 0 ≤ RF.ordAt τ (f ^ 2 - 1) :=
    (((hf.pow 2).mono (by simp)).sub hone).resolve_left hwne
  rw [IsMarkC, hsplit] at hmark
  have hpf : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜)) := ((hf.pow 2).mono (by simp)).sub hone
  rcases lt_or_ge 0 (RF.ordAt τ f) with hlt | hle
  · have hfpos : RF.OrdGE τ 1 f := Or.inr hlt
    have h1 : RF.OrdGE τ (s : ℤ) (f ^ s) := (hfpos.pow s).mono (le_of_eq (by push_cast; ring))
    have h2 : RF.OrdGE τ 0 ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) := by simpa using hpf.pow A
    refine (h1.mul h2).mono ?_
    have hs' : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    omega
  · have hwpos : 0 < RF.ordAt τ (f ^ 2 - 1) := by omega
    have hwp : RF.OrdGE τ 1 ((f ^ 2 - 1 : RatFunc 𝕜)) := Or.inr hwpos
    have h2 : RF.OrdGE τ (A : ℤ) ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) :=
      (hwp.pow A).mono (le_of_eq (by push_cast; ring))
    have h1 : RF.OrdGE τ 0 (f ^ s) := by simpa using hf.pow s
    refine (h1.mul h2).mono ?_
    have hA' : (1 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA
    omega

/-- Away from the marked points the logarithmic derivative is regular (plan_C §1.4: the residue
`ord(f−1) + ord(f+1) − 2 ord(f)` vanishes). -/
lemma ordGE_ell_of_not_mark {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0)
    (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) (hnm : ¬ IsMarkC f τ) : RF.OrdGE τ 0 (ell f) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hwne : (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0 := by
    intro hc
    refine h1 ?_
    have : (f - 1) * (f + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h h2
  have hfact : (f ^ 2 - 1 : RatFunc 𝕜) = (f - 1) * (f + 1) := by ring
  have hsplit : RF.ordAt τ (f * (f ^ 2 - 1))
      = RF.ordAt τ f + (RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1)) := by
    rw [RF.ordAt_mul τ hfne hwne, hfact, RF.ordAt_mul τ h1 h2]
  have hf0 : 0 ≤ RF.ordAt τ f := hf.resolve_left hfne
  have ha0 : 0 ≤ RF.ordAt τ (f - 1) := (hf.sub hone).resolve_left h1
  have hb0 : 0 ≤ RF.ordAt τ (f + 1) := (hf.add hone).resolve_left h2
  rw [IsMarkC, hsplit] at hnm
  push_neg at hnm
  have hzero : RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f = 0 := by omega
  have := res_of τ hfne h1 h2
  rw [hzero] at this
  exact this.ordGE_zero

/-! ## (Z) and infinity: the pole bookkeeping (plan_C §1.6) -/

/-- At a pole of order `m` of `f` and `n` of `g`, every `B_k` vanishes to order
`2mu + 2nv − w` (the weight `w` is exact, so this bound is uniform in the monomial). -/
lemma ordGE_jetSum_pole (c : Cert) {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    {j : Jet} (hj : jetOK c j = true) :
    RF.OrdGE τ (2 * (m : ℤ) * j.u + 2 * (n : ℤ) * j.v - (c.w : ℤ)) (jetSum f g j) := by
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => 2 * (m : ℤ) - (i : ℤ))).sum)
      ((mm.c.map (jet f)).prod) :=
    ordGE_listProd' _ _ mm.c fun i hi => jet_ordGE_pole hm (hc1 i hi).1 hf
  have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => 2 * (n : ℤ) - (i : ℤ))).sum)
      ((mm.d.map (jet g)).prod) :=
    ordGE_listProd' _ _ mm.d fun i hi => jet_ordGE_pole hn (hd1 i hi).1 hg
  rw [jetMono]
  refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
  rw [sum_map_const_sub, sum_map_const_sub, hcu, hdv]
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by exact_mod_cast hw
  push_cast
  linarith

/-- At a pole at infinity every `B_k` vanishes to order `2mu + 2nv + w`. -/
lemma infGE_jetSum (c : Cert) {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) {j : Jet} (hj : jetOK c j = true) :
    RF.InfGE (2 * (m : ℤ) * j.u + 2 * (n : ℤ) * j.v + (c.w : ℤ)) (jetSum f g j) := by
  refine infGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  have h1 : RF.InfGE ((mm.c.map (fun (i : ℕ) => 2 * (m : ℤ) + (i : ℤ))).sum)
      ((mm.c.map (jet f)).prod) :=
    infGE_listProd' _ _ mm.c fun i hi => jet_infGE hm (hc1 i hi).1 hf
  have h2 : RF.InfGE ((mm.d.map (fun (i : ℕ) => 2 * (n : ℤ) + (i : ℤ))).sum)
      ((mm.d.map (jet g)).prod) :=
    infGE_listProd' _ _ mm.d fun i hi => jet_infGE hn (hd1 i hi).1 hg
  rw [jetMono]
  refine (((infGE_intCast _).mul h1).mul h2).mono ?_
  rw [sum_map_const_add, sum_map_const_add, hcu, hdv]
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by exact_mod_cast hw
  push_cast
  linarith

/-- **(Z)**: at a common pole of the coordinates (the second pole `t = 0` of the Laurent case),
`ord J ≥ (n − m) − w` (plan_C §1.6, last bullet).  Uses the slack inequality, task T11. -/
theorem ordGE_Jval_pole (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ)) (hslack : SlackOK c m n) :
    RF.OrdGE τ ((n : ℤ) - (m : ℤ) - (c.w : ℤ)) (Jval c f g) := by
  have hfo : RF.OrdGE τ (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.OrdGE τ (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := by simpa using ordGE_intCast τ 1
  have hf2 : RF.OrdGE τ (-(2 * (m : ℤ))) (f ^ 2) :=
    (hfo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hg2 : RF.OrdGE τ (-(2 * (n : ℤ))) (g ^ 2) :=
    (hgo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hwf : RF.OrdGE τ (-(2 * (m : ℤ))) ((f ^ 2 - 1 : RatFunc 𝕜)) :=
    hf2.sub (hone.mono (by omega))
  have hwg : RF.OrdGE τ (-(2 * (n : ℤ))) ((g ^ 2 - 1 : RatFunc 𝕜)) :=
    hg2.sub (hone.mono (by omega))
  have hpre : RF.OrdGE τ (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
      - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) :=
    (((hfo.pow c.s).mul (hgo.pow c.t0)).mul (hwf.pow c.A)).mul (hwg.pow c.B)
      |>.mono (le_of_eq (by push_cast; ring))
  have hsum : RF.OrdGE τ (((n : ℤ) - (m : ℤ) - (c.w : ℤ))
      - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
        - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
      (∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    have hjsum := ordGE_jetSum_pole c hm hn hf hg (jetOK_getD hjets k)
    have hrsum : RF.OrdGE τ ((((n : ℤ) - (m : ℤ) - (c.w : ℤ))
        - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
          - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
        - (2 * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + 2 * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) - (c.w : ℤ)))
        (rowSum f g (c.rows.getD k [])) := by
      refine ordGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [Iv, Jv] at hsl
      refine (((ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul (hfo.pow (2 * r.a))).mul
        (hgo.pow (2 * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [Jval]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

/-- **The order at infinity**: `ord_∞ J ≥ (n − m) + w` (plan_C §1.6).  The *leading coefficient*
is task T12; only the bound is proved here. -/
theorem infGE_Jval (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) (hslack : SlackOK c m n) :
    RF.InfGE ((n : ℤ) - (m : ℤ) + (c.w : ℤ)) (Jval c f g) := by
  have hfo : RF.InfGE (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.InfGE (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hone : RF.InfGE 0 (1 : RatFunc 𝕜) := by simpa using infGE_intCast (𝕜 := 𝕜) 1
  have hf2 : RF.InfGE (-(2 * (m : ℤ))) (f ^ 2) :=
    (hfo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hg2 : RF.InfGE (-(2 * (n : ℤ))) (g ^ 2) :=
    (hgo.pow 2).mono (le_of_eq (by push_cast; ring))
  have hwf : RF.InfGE (-(2 * (m : ℤ))) ((f ^ 2 - 1 : RatFunc 𝕜)) :=
    hf2.sub (hone.mono (by omega))
  have hwg : RF.InfGE (-(2 * (n : ℤ))) ((g ^ 2 - 1 : RatFunc 𝕜)) :=
    hg2.sub (hone.mono (by omega))
  have hpre : RF.InfGE (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
      - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) :=
    (((hfo.pow c.s).mul (hgo.pow c.t0)).mul (hwf.pow c.A)).mul (hwg.pow c.B)
      |>.mono (le_of_eq (by push_cast; ring))
  have hsum : RF.InfGE (((n : ℤ) - (m : ℤ) + (c.w : ℤ))
      - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
        - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
      (∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.InfGE.sum fun k _ => ?_
    have hjsum := infGE_jetSum c hm hn hf hg (jetOK_getD hjets k)
    have hrsum : RF.InfGE ((((n : ℤ) - (m : ℤ) + (c.w : ℤ))
        - (-(m : ℤ) * (c.s : ℤ) - 2 * (m : ℤ) * (c.A : ℤ)
          - (n : ℤ) * (c.t0 : ℤ) - 2 * (n : ℤ) * (c.B : ℤ)))
        - (2 * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + 2 * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) + (c.w : ℤ)))
        (rowSum f g (c.rows.getD k [])) := by
      refine infGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [Iv, Jv] at hsl
      refine (((infGE_intCast ((r.cp : ℤ) - r.cn)).mul (hfo.pow (2 * r.a))).mul
        (hgo.pow (2 * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [Jval]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

end JSP773.TriC2
