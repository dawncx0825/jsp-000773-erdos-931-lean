import JSP773.TriC2Ord

/-!
# Appendix C (k = ℓ = 3): the local expansion identity at a common marked point (plan_C §1.4,
steps 1–3; the last leaf of task T7)

`JSP773.TriC2.ordGE_Jval_mark` (in `TriC2Ord.lean`) reduces the marked-point regularity **(M)** to
one algebraic identity, its hypothesis `hexp`:

  `x^w · J = u_f · u_g · aeval val (Pi c centF centG p q)`,  `x = t − τ`,

for suitable values `val` of the formal variables and units `u_f`, `u_g`.  This file supplies that
identity, with

* `u_f = (f² − 1)^A` at the centre level (`centF = true`, `r = −2`, `f(τ) = 0`) and `u_f = f^s` at
  an outer level (`centF = false`, `r = 1`, `f(τ) = ±1`) — `markU`;
* `ϖ_f = f` resp. `f² − 1` (the factor whose order at `τ` is exactly `p`), and the error terms
  `S_i = r⁻¹ · x^i F_i − p(−1)^{i−1}` of `JSP773.TriC2.jet_at_mark` — `markVal`.

The three steps of plan_C §1.4 are

1. `mark_jpol`: `r^u h^v · aeval val (jpol p q B_k) = x^w · B_k(F, G)`, because every factor
   `p ε_i + S_i` evaluates to `r⁻¹ x^i F_i` and `Σ D₁ + Σ D₂ = w` (`monoOK`);
2. `aeval_wpol_mark`: `u · aeval val (wpol …) = h^s (h²−1)^A h^{2a}` — a single power at the centre
   level, and the binomial expansion `(1 + ϖ)^a` (`add_pow`) at an outer level;
3. `Jval_mark_expand`: the two assembled over the rows and the jet list.

`ordGE_Jval_mark_expand` is the composition with `ordGE_Jval_mark`: no further glue is needed.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC2

open MvPolynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## The data of the expansion -/

/-- The level constant `r = −2` (centre level, `f(τ) = 0`) resp. `r = 1` (outer level,
`f(τ) = ±1`) of plan_C §1.4. -/
def markR : Bool → ℤ
  | true => -2
  | false => 1

/-- `r⁻¹`: the inverse of the level constant `r = −2` (centre level) resp. `r = 1` (outer level). -/
def markRInv (𝕜 : Type*) [Field 𝕜] : Bool → 𝕜
  | true => (-2 : 𝕜)⁻¹
  | false => 1

/-- The unit factor of plan_C §1.4 step 2: at the centre level `(f² − 1)^A` is the unit and
`f^{s + 2a}` carries the order, at an outer level `f^s` is the unit and `(f² − 1)^{A + i}` carries
the order. -/
def markU (sB aB : ℕ) (center : Bool) (h : RatFunc 𝕜) : RatFunc 𝕜 :=
  if center then (h ^ 2 - 1) ^ aB else h ^ sB

/-- The values of the formal variables at a common marked point `τ` (plan_C §1.4):
`ϖ_f`, `ϖ_g` are the prefactor halves whose order is `p` resp. `q`, and `S_i`, `T_i` are the error
terms of `JSP773.TriC2.jet_at_mark`. -/
def markVal (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) : Var → RatFunc 𝕜
  | Var.wf => if centF then f else f ^ 2 - 1
  | Var.wg => if centG then g else g ^ 2 - 1
  | Var.S i => RatFunc.C (markRInv 𝕜 centF) * ((RatFunc.X - RatFunc.C τ) ^ i * jet f i)
      - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
  | Var.T i => RatFunc.C (markRInv 𝕜 centG) * ((RatFunc.X - RatFunc.C τ) ^ i * jet g i)
      - RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))

/-! ## Small rewriting lemmas -/

private lemma markU_true (sB aB : ℕ) (h : RatFunc 𝕜) :
    markU sB aB true h = (h ^ 2 - 1) ^ aB := by
  rw [markU]; simp

private lemma markU_false (sB aB : ℕ) (h : RatFunc 𝕜) : markU sB aB false h = h ^ sB := by
  rw [markU]; simp

private lemma lev_true (u : ℕ) : lev true u = (-2 : ℤ) ^ u := by rw [lev]; simp

private lemma lev_false (u : ℕ) : lev false u = 1 := by rw [lev]; simp

private lemma facI_true (sB aB Z a : ℕ) :
    facI true sB aB Z a = if sB + 2 * a == Z then 1 else 0 := by
  rw [facI]; simp

private lemma facI_false (sB aB Z a : ℕ) :
    facI false sB aB Z a = if Z < aB then 0 else ((a.choose (Z - aB) : ℕ) : ℤ) := by
  rw [facI, if_neg (by simp), binom_eq_choose]

private lemma eps_succ (j : ℕ) : eps (j + 1) = (-1 : ℤ) ^ j := by
  rcases Nat.even_or_odd j with hj | hj
  · have h2 : (j + 1) % 2 = 1 := by have := Nat.even_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_neg (by simp [h2])]
  · have h2 : (j + 1) % 2 = 0 := by have := Nat.odd_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_pos (by simp [h2])]

/-- `ε_i = (−1)^{i−1}` for a real label `i ≥ 1`. -/
private lemma eps_eq {i : ℕ} (hi : 1 ≤ i) : eps i = (-1 : ℤ) ^ (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact eps_succ j

/-- `r^u · (r⁻¹)^u = 1`. -/
private lemma mark_lev_inv (center : Bool) (u : ℕ) :
    ((lev center u : ℤ) : RatFunc 𝕜) * RatFunc.C (markRInv 𝕜 center) ^ u = 1 := by
  have h2 : (-2 : 𝕜) ≠ 0 := by norm_num
  rw [← map_intCast (RatFunc.C (K := 𝕜)), ← map_pow, ← map_mul]
  refine Eq.trans (congrArg RatFunc.C ?_) (map_one _)
  cases center with
  | false =>
    rw [lev_false, markRInv]
    norm_num
  | true =>
    rw [lev_true, markRInv]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ h2, one_pow]

/-! ## Generic list and algebra helpers -/

private lemma getD_mem_or_eq' {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq' l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

private lemma aeval_listSum (val : Var → RatFunc 𝕜) :
    ∀ L : List Pol, MvPolynomial.aeval val L.sum
      = (L.map (fun P => MvPolynomial.aeval val P)).sum
  | [] => by simp
  | P :: L => by
    rw [List.sum_cons, map_add, aeval_listSum val L, List.map_cons, List.sum_cons]

private lemma listSum_mul_congr {α : Type*} {a b : RatFunc 𝕜} (φ ψ : α → RatFunc 𝕜) :
    ∀ (l : List α), (∀ x ∈ l, a * φ x = b * ψ x) →
      a * (l.map φ).sum = b * (l.map ψ).sum
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, mul_add,
      h x (by simp), listSum_mul_congr φ ψ l fun y hy => h y (by simp [hy])]

private lemma cancel_two (LF LG CF CG z xc xd Pc Pd : RatFunc 𝕜)
    (hF : LF * CF = 1) (hG : LG * CG = 1) :
    LF * LG * (z * (CF * xc * Pc) * (CG * xd * Pd)) = xc * xd * (z * Pc * Pd) := by
  linear_combination (LG * CG * (z * xc * xd * Pc * Pd)) * hF + (z * xc * xd * Pc * Pd) * hG

private lemma mul_rearrange (uF uG WF WG z XF XG : RatFunc 𝕜)
    (hF : uF * WF = XF) (hG : uG * WG = XG) :
    uF * uG * (z * WF * WG) = XF * XG * z := by
  linear_combination (uG * WG * z) * hF + XF * z * hG

private lemma mul_rearrange3 (A B L aR aJ PR XJ : RatFunc 𝕜)
    (h1 : A * B * aR = PR) (h2 : L * aJ = XJ) :
    A * B * (L * (aR * aJ)) = XJ * PR := by
  linear_combination (L * aJ) * h1 + PR * h2

/-! ## Step 1: the jet factor -/

/-- **plan_C §1.4, step 1.**  Every factor `p ε_i + S_i` of the formal expansion evaluates to
`r⁻¹ · x^i F_i`, so the whole product is `(r⁻¹)^{|D|} x^{ΣD} ∏_{i ∈ D} F_i`. -/
private lemma aeval_prodL_mark (val : Var → RatFunc 𝕜) (ctor : ℕ → Var) (F : ℕ → RatFunc 𝕜)
    (ρ : 𝕜) (τ : 𝕜) (p : ℕ)
    (hval : ∀ i, 1 ≤ i → val (ctor i)
      = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i)
        - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) :
    ∀ (l : List ℕ), (∀ i ∈ l, 1 ≤ i) →
      MvPolynomial.aeval val (prodL ctor (p : ℤ) l)
        = RatFunc.C ρ ^ l.length * (RatFunc.X - RatFunc.C τ) ^ l.sum * (l.map F).prod
  | [], _ => by
    rw [prodL, List.length_nil, List.sum_nil, List.map_nil, List.prod_nil, map_one]
    ring
  | i :: l, hl => by
    have hi : 1 ≤ i := hl i (by simp)
    have ih := aeval_prodL_mark val ctor F ρ τ p hval l fun j hj => hl j (by simp [hj])
    have hcast : (algebraMap ℤ (RatFunc 𝕜)) ((p : ℤ) * eps i)
        = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
      rw [eps_eq hi, eq_intCast, ← map_intCast (RatFunc.C (K := 𝕜))]
    have hfac : MvPolynomial.aeval val (facL ctor (p : ℤ) i)
        = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i) := by
      rw [facL, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hcast, hval i hi]
      ring
    rw [prodL, map_mul, hfac, ih, List.length_cons, List.sum_cons, List.map_cons, List.prod_cons,
      pow_succ, pow_add]
    ring

/-- **plan_C §1.4, step 1**, for one `B_k`: the level constants `r^u h^v` turn the formal
expansion of `B_k` in the error terms into `x^w · B_k(F, G)`. -/
lemma mark_jpol (c : Cert) (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    {j : Jet} (hj : jetOK c j = true) :
    ((lev centF j.u * lev centG j.v : ℤ) : RatFunc 𝕜)
        * MvPolynomial.aeval (markVal centF centG f g τ p q) (jpol p q j)
      = (RatFunc.X - RatFunc.C τ) ^ c.w * jetSum f g j := by
  rw [jpol, aeval_listSum, List.map_map, jetSum]
  refine listSum_mul_congr _ _ j.ms fun m hm => ?_
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec (monoOK_of_mem hj hm)
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast,
    aeval_prodL_mark (markVal centF centG f g τ p q) Var.S (jet f) (markRInv 𝕜 centF) τ p
      (fun i _ => rfl) m.c (fun i hi => (hc1 i hi).1),
    aeval_prodL_mark (markVal centF centG f g τ p q) Var.T (jet g) (markRInv 𝕜 centG) τ q
      (fun i _ => rfl) m.d (fun i hi => (hd1 i hi).1),
    jetMono, hcu, hdv, ← hw, pow_add, Int.cast_mul]
  exact cancel_two _ _ _ _ _ _ _ _ _ (mark_lev_inv centF j.u) (mark_lev_inv centG j.v)

/-! ## Step 2: the function factor -/

/-- **plan_C §1.4, step 2.**  With the unit factor in front, the function-factor polynomial
evaluates to `h^s (h² − 1)^A h^{2a}`: a single power `ϖ^{s+2a}` at the centre level, the binomial
expansion `ϖ^A (1 + ϖ)^a` at an outer level. -/
private lemma aeval_wpol_mark (center : Bool) (sB aB bd a : ℕ) (v : Var)
    (val : Var → RatFunc 𝕜) (h : RatFunc 𝕜) (hv : val v = if center then h else h ^ 2 - 1)
    (hb1 : sB + 2 * a ≤ bd) (hb2 : aB + a ≤ bd) :
    markU sB aB center h * MvPolynomial.aeval val (wpol center sB aB bd a v)
      = h ^ sB * (h ^ 2 - 1) ^ aB * h ^ (2 * a) := by
  have hsum : MvPolynomial.aeval val (wpol center sB aB bd a v)
      = ∑ Z ∈ Finset.range (bd + 1),
          ((facI center sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
    rw [wpol, map_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, eq_intCast]
  rw [hsum]
  cases center with
  | true =>
    have hv' : val v = h := by rw [hv]; simp
    have hone : ∑ Z ∈ Finset.range (bd + 1),
        ((facI true sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z = h ^ (sB + 2 * a) := by
      rw [Finset.sum_eq_single (sB + 2 * a)]
      · rw [facI_true, if_pos (by simp), hv']
        norm_num
      · intro Z _ hZ
        rw [facI_true, if_neg (by simp; omega)]
        norm_num
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    rw [hone, markU_true, pow_add]
    ring
  | false =>
    have hv' : val v = h ^ 2 - 1 := by rw [hv]; simp
    have hstep1 : ∑ Z ∈ Finset.range (bd + 1),
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
        = ∑ Z ∈ Finset.range (aB + (a + 1)),
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
      refine (Finset.sum_subset (Finset.range_subset.2 fun x hx => Finset.mem_range.2 (by omega))
        ?_).symm
      intro Z hZ hZ'
      simp only [Finset.mem_range] at hZ hZ'
      rw [facI_false, if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      norm_num
    have hstep2 : ∑ Z ∈ Finset.range (aB + (a + 1)),
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
        = (h ^ 2 - 1) ^ aB * ((h ^ 2 - 1) + 1) ^ a := by
      rw [Finset.sum_range_add]
      have hz1 : ∑ Z ∈ Finset.range aB,
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z = 0 := by
        refine Finset.sum_eq_zero fun Z hZ => ?_
        rw [Finset.mem_range] at hZ
        rw [facI_false, if_pos hZ]
        norm_num
      rw [hz1, zero_add, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [facI_false, if_neg (by omega), Nat.add_sub_cancel_left, hv', pow_add]
      push_cast
      ring
    have hone : ((h ^ 2 - 1 : RatFunc 𝕜) + 1) = h ^ 2 := by ring
    rw [hstep1, hstep2, markU_false, hone, ← pow_mul]
    ring

/-! ## Step 3: the assembly -/

/-- The rows of one `k`, with their function factors expanded (plan_C §1.4 step 2). -/
lemma mark_rpol (c : Cert) (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q k : ℕ)
    (hrk : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w) :
    markU c.s c.A centF f * markU c.t0 c.B centG g
        * MvPolynomial.aeval (markVal centF centG f g τ p q) (rpol c centF centG k)
      = f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B
        * rowSum f g (c.rows.getD k []) := by
  rw [rpol, aeval_listSum, List.map_map, rowSum]
  refine listSum_mul_congr _ _ (c.rows.getD k []) fun r hr => ?_
  have hra := (hrk r hr).1
  have hrb := (hrk r hr).2
  have hA := aeval_wpol_mark centF c.s c.A (lbound c) r.a Var.wf
    (markVal centF centG f g τ p q) f rfl (by rw [lbound]; omega) (by rw [lbound]; omega)
  have hB := aeval_wpol_mark centG c.t0 c.B (lbound c) r.b Var.wg
    (markVal centF centG f g τ p q) g rfl (by rw [lbound]; omega) (by rw [lbound]; omega)
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast, mul_rearrange _ _ _ _ _ _ _ hA hB]
  ring

/-- **The local expansion identity at a common marked point** (plan_C §1.4, steps 1–3): the
hypothesis `hexp` of `JSP773.TriC2.ordGE_Jval_mark`. -/
theorem Jval_mark_expand (c : Cert) (hc : certOK c = true) (centF centG : Bool)
    (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) :
    (RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g
      = markU c.s c.A centF f * markU c.t0 c.B centG g
        * MvPolynomial.aeval (markVal centF centG f g τ p q) (Pi c centF centG p q) := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  have hL : (RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g
      = ∑ k ∈ Finset.range c.jets.length,
        ((RatFunc.X - RatFunc.C τ) ^ c.w
            * (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B))
          * (rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    rw [Jval, ← mul_assoc, Finset.mul_sum]
  rw [hL, Pi, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := jetOK_getD hjets k
  have hrk : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w := by
    intro r hr
    rcases getD_mem_or_eq' c.rows k ([] : List Row) with h | h
    · exact hrows _ h r hr
    · rw [h] at hr
      exact absurd hr (by simp)
  refine Eq.symm ?_
  rw [map_mul (MvPolynomial.aeval (markVal centF centG f g τ p q)),
    map_mul (MvPolynomial.aeval (markVal centF centG f g τ p q)), MvPolynomial.aeval_C,
    eq_intCast, mul_rearrange3 _ _ _ _ _ _ _ (mark_rpol c centF centG f g τ p q k hrk)
      (mark_jpol c centF centG f g τ p q hjk)]
  ring

/-! ## The error terms really are the ones `jet_at_mark` bounds -/

private lemma markRInv_mul_markR (center : Bool) :
    (markRInv 𝕜 center) * ((markR center : ℤ) : 𝕜) = 1 := by
  cases center with
  | false =>
    simp only [markRInv, markR]
    norm_num
  | true =>
    simp only [markRInv, markR]
    rw [show (((-2 : ℤ) : 𝕜)) = (-2 : 𝕜) by norm_num]
    exact inv_mul_cancel₀ (by norm_num)

/-- **The hypothesis `hS` of `ordGE_Jval_mark`**: at a marked point of residue `r·p` the error
term `S_i = r⁻¹ x^i F_i − p(−1)^{i−1}` vanishes to order `i` (`JSP773.TriC2.jet_at_mark`). -/
lemma markVal_S_ordGE (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hres : Res f τ (markR centF * (p : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.S i)) := by
  have hc : RatFunc.C (markRInv 𝕜 centF)
        * RatFunc.C (((markR centF * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    linear_combination ((p : 𝕜) * (-1 : 𝕜) ^ (i - 1)) * markRInv_mul_markR (𝕜 := 𝕜) centF
  have hval : markVal centF centG f g τ p q (Var.S i)
      = RatFunc.C (markRInv 𝕜 centF)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jet f i
          - RatFunc.C (((markR centF * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markVal, mul_sub, hc]
  rw [hval]
  simpa using (RF.OrdGE.C τ (markRInv 𝕜 centF)).mul (jet_at_mark hres hi)

/-- **The hypothesis `hT` of `ordGE_Jval_mark`**, on the `g` side. -/
lemma markVal_T_ordGE (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hres : Res g τ (markR centG * (q : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.T i)) := by
  have hc : RatFunc.C (markRInv 𝕜 centG)
        * RatFunc.C (((markR centG * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    linear_combination ((q : 𝕜) * (-1 : 𝕜) ^ (i - 1)) * markRInv_mul_markR (𝕜 := 𝕜) centG
  have hval : markVal centF centG f g τ p q (Var.T i)
      = RatFunc.C (markRInv 𝕜 centG)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jet g i
          - RatFunc.C (((markR centG * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markVal, mul_sub, hc]
  rw [hval]
  simpa using (RF.OrdGE.C τ (markRInv 𝕜 centG)).mul (jet_at_mark hres hi)

/-- **(M) with the expansion identity supplied**: `JSP773.TriC2.ordGE_Jval_mark` composed with
`Jval_mark_expand`, with no further glue. -/
theorem ordGE_Jval_mark_expand (c : Cert) (hc : certOK c = true) (centF centG : Bool)
    {f g : RatFunc 𝕜} {τ : 𝕜} {p q : ℕ}
    (hwf : RF.OrdGE τ (p : ℤ) (markVal centF centG f g τ p q Var.wf))
    (hwg : RF.OrdGE τ (q : ℤ) (markVal centF centG f g τ p q Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.T i)))
    (hufne : markU c.s c.A centF f ≠ 0) (hugne : markU c.t0 c.B centG g ≠ 0)
    (huf : RF.ordAt τ (markU c.s c.A centF f) = 0)
    (hug : RF.ordAt τ (markU c.t0 c.B centG g) = 0)
    (hmarks : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ), 1 ≤ Xf → 1 ≤ Yg →
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w → specCoef c centF centG Xf Yg p q D₁ D₂ = 0) :
    RF.OrdGE τ 0 (Jval c f g) :=
  ordGE_Jval_mark c hc centF centG (markVal centF centG f g τ p q) (markU c.s c.A centF f)
    (markU c.t0 c.B centG g) hwf hwg hS hT hufne hugne huf hug
    (Jval_mark_expand c hc centF centG f g τ p q) hmarks

end JSP773.TriC2
