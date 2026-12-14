import JSP773.TriD1
import JSP773.TriD3

/-!
# The leading coefficient of `JvalG` at infinity, main class `(I, J)`

The general-format counterpart of `JSP773.TriC6.leadInf_Jval` / `Jval_ne_zero`:

  `J = λ^{−I} μ^{−J} · P^h(m, n)/w! · t^{−(mI+nJ)−w} + (lower order)`,
  `P = JSP773.TriD.classPolyG c S T I J`.

Three things differ from the `(3, 3)` chain and are what make the general normalisation work out:

* the prefactor is `∏_i (f − v_i)^{e_i}`, of degree `S.pre = Σ_i e_i`, so its leading coefficient is
  `λ^{S.pre}` — simpler than `(f²−1)^A`;
* a jet contributes `jetCoG · λ^{−A}` with `A = S.dA`, not `jetCo · λ^{−2}`, so the
  falling-factorial identity `JSP773.TriC6.descJet_sound` — which is an identity in `ℤ[x, y]` and
  therefore format-independent — is used at `x = −A·m`, `y = −B·n` instead of `(−2m, −2n)`;
* consequently the per-monomial constant is `C^u E^v (−A)^{Σc−u} (−B)^{Σr−v}`
  (`JSP773.TriD.monoCoefG`), and **no global `(−2)^w` is left over**: for `triSide`, where
  `A = B = C = E = 2`, that constant is `(−2)^w (−1)^{u+v}`, which is exactly
  `JSP773.TriC3.monoCoef`'s `(−1)^{u+v}` together with the `(−2)^w` that
  `JSP773.TriC6.leadInf_Jval` carries outside the polynomial.

`RowsOKG` is the row hypothesis (main class, or strictly lower); at a slope strictly inside a range
it comes from `JSP773.TriD.slack_soundG` and `slack_eqG` (`rowsOKG_of_slackOKG`).  At a *closed*
endpoint `RowsOKG` is false and the tie-group route of `JSP773/TriC8Lead.lean` is needed instead;
that is the one piece of the general chain still owed.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriD

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## Small arithmetic facts -/

private lemma length_le_natSum : ∀ (l : List ℕ), (∀ i ∈ l, 1 ≤ i) → l.length ≤ natSum l
  | [], _ => by simp [natSum]
  | i :: l, h => by
    have h1 : 1 ≤ i := h i (by simp)
    have := length_le_natSum l fun x hx => h x (by simp [hx])
    rw [List.length_cons, natSum]
    omega

lemma sum_map_mul_rightG {α : Type*} (φ : α → RatFunc 𝕜) (J : RatFunc 𝕜) : ∀ l : List α,
    (l.map φ).sum * J = (l.map (fun x => φ x * J)).sum
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, sum_map_mul_rightG φ J l, List.map_cons,
      List.sum_cons]

/-! ## One monomial of a `B_k`, with the general jets -/

/-- The leading coefficient of one monomial of a `B_k` at infinity, with `λ^{−A u} μ^{−B v}`
stripped off.  `JSP773.TriC6.monoLead` is the `triSide` case. -/
def monoLeadG (S T : SideG) (M N : 𝕜) (mm : Mono) : 𝕜 :=
  (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
    * (mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) M)).prod
    * (mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) N)).prod

/-- `B_k`'s leading coefficient, with `λ^{−A u} μ^{−B v}` stripped off. -/
def jetLeadG (S T : SideG) (M N : 𝕜) (jt : Jet) : 𝕜 := (jt.ms.map (monoLeadG S T M N)).sum

private lemma prod_jetCoG (cL AA x : 𝕜) : ∀ l : List ℕ,
    (l.map (jetCoG cL AA x)).prod * ((facProd l : ℕ) : 𝕜)
      = (-(cL * AA⁻¹)) ^ l.length * ffProd (-(AA * x)) l
  | [] => by simp [ffProd, facProd]
  | i :: l => by
    have hfac : (((i - 1).factorial : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [List.map_cons, List.prod_cons, facProd, facN_eq, ffProd_cons, List.length_cons, jetCoG,
      Nat.cast_mul, pow_succ]
    calc -(cL * AA⁻¹ * ffR (-(AA * x)) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹
            * (l.map (jetCoG cL AA x)).prod
            * ((((i - 1).factorial : ℕ) : 𝕜) * ((facProd l : ℕ) : 𝕜))
        = (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (((i - 1).factorial : ℕ) : 𝕜)
            * (-(cL * AA⁻¹) * ffR (-(AA * x)) i)
            * ((l.map (jetCoG cL AA x)).prod * ((facProd l : ℕ) : 𝕜)) := by ring
      _ = (-(cL * AA⁻¹) * ffR (-(AA * x)) i)
            * ((-(cL * AA⁻¹)) ^ l.length * ffProd (-(AA * x)) l) := by
              rw [inv_mul_cancel₀ hfac, one_mul, prod_jetCoG cL AA x l]
      _ = _ := by ring

/-- `jetMonoG`'s leading coefficient at infinity. -/
lemma jetMonoG_leadInf {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} {mm : Mono} (hwf : monoWF w o u v fw mm = true) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (v : ℤ) - (w : ℤ))
      (monoLeadG S T (m : 𝕜) (n : 𝕜) mm * ((lam ^ S.dA)⁻¹) ^ u * ((mu ^ T.dA)⁻¹) ^ v)
      (jetMonoG S T f g mm) := by
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec hwf
  obtain ⟨hc1, hd1⟩ := monoWF_labels hwf
  have hcf : LeadInf ((mm.c.map (fun (i : ℕ) => -((S.dA : ℤ) * (m : ℤ)) - (i : ℤ))).sum)
      ((mm.c.map (fun (i : ℕ) =>
        jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) (m : 𝕜) i * (lam ^ S.dA)⁻¹)).prod)
      ((mm.c.map (jetG S f)).prod) :=
    leadInf_listProd _ _ _ mm.c fun i hi => jetG_leadInf hS hm (hc1 i hi) hlam hf
  have hdg : LeadInf ((mm.d.map (fun (i : ℕ) => -((T.dA : ℤ) * (n : ℤ)) - (i : ℤ))).sum)
      ((mm.d.map (fun (i : ℕ) =>
        jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) (n : 𝕜) i * (mu ^ T.dA)⁻¹)).prod)
      ((mm.d.map (jetG T g)).prod) :=
    leadInf_listProd _ _ _ mm.d fun i hi => jetG_leadInf hT hn (hd1 i hi) hmu hg
  rw [sum_map_const_sub, hcu] at hcf
  rw [sum_map_const_sub, hdv] at hdg
  rw [prod_map_mul_const, hcu] at hcf
  rw [prod_map_mul_const, hdv] at hdg
  have hz := leadInf_intCast (𝕜 := 𝕜) ((mm.zp : ℤ) - mm.zn)
  have hall := (hz.mul hcf).mul hdg
  have hws : ((mm.c.sum : ℕ) : ℤ) + ((mm.d.sum : ℕ) : ℤ) = (w : ℤ) := by
    have h2 : mm.c.sum + mm.d.sum = w := by
      rw [← natSum_eq, ← natSum_eq]; exact hwt
    exact_mod_cast h2
  have hdeg : (0 : ℤ) + (-((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - ((mm.c.sum : ℕ) : ℤ))
      + (-((T.dA : ℤ) * (n : ℤ)) * (v : ℤ) - ((mm.d.sum : ℕ) : ℤ))
      = -((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (v : ℤ) - (w : ℤ) := by
    linarith
  rw [jetMonoG, monoLeadG, ← hdeg,
    show (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * (mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) (m : 𝕜))).prod
          * (mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) (n : 𝕜))).prod
          * ((lam ^ S.dA)⁻¹) ^ u * ((mu ^ T.dA)⁻¹) ^ v
        = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * ((mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) (m : 𝕜))).prod
              * ((lam ^ S.dA)⁻¹) ^ u)
          * ((mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) (n : 𝕜))).prod
              * ((mu ^ T.dA)⁻¹) ^ v) from by ring]
  exact hall

private lemma jetSumG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF w o u v fw mm = true) →
      LeadInf (-((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (v : ℤ) - (w : ℤ))
        ((ms.map (monoLeadG S T (m : 𝕜) (n : 𝕜))).sum * ((lam ^ S.dA)⁻¹) ^ u
          * ((mu ^ T.dA)⁻¹) ^ v)
        ((ms.map (jetMonoG S T f g)).sum)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil, zero_mul]
      exact leadInf_zero _
  | mm :: ms, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := jetMonoG_leadInf hS hT hm hn hlam hmu hf hg (h mm (by simp))
    have h2 := jetSumG_aux hS hT hm hn hlam hmu hf hg ms fun x hx => h x (by simp [hx])
    have := h1.add h2
    convert this using 2
    ring

lemma jetSumG_leadInf {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o fw : ℕ} {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF w o jt.u jt.v fw mm = true) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) * (jt.u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (jt.v : ℤ) - (w : ℤ))
      (jetLeadG S T (m : 𝕜) (n : 𝕜) jt * ((lam ^ S.dA)⁻¹) ^ jt.u * ((mu ^ T.dA)⁻¹) ^ jt.v)
      (jetSumG S T f g jt) := by
  rw [jetSumG, jetLeadG]
  exact jetSumG_aux hS hT hm hn hlam hmu hf hg jt.ms hwf

/-! ## From `jetLeadG` to `classPolyG` -/

/-- The per-monomial identity: the leading coefficient a monomial produces, in terms of the
certificate's own `κ = z·(w!/∏(ν−1)!)` and the falling factorials. -/
private lemma monoLeadG_eq {S T : SideG} {w o u v : ℕ} {mm : Mono}
    (hwf : monoWF w o u v (facN w) mm = true) (M N : 𝕜) :
    monoLeadG S T M N mm * (w.factorial : 𝕜)
      = ((kappa (facN w) mm : ℤ) : 𝕜)
        * ((-(((S.cLead : ℤ) : 𝕜) * ((S.dA : ℕ) : 𝕜)⁻¹)) ^ u
            * (-(((T.cLead : ℤ) : 𝕜) * ((T.dA : ℕ) : 𝕜)⁻¹)) ^ v)
        * (ffProd (-(((S.dA : ℕ) : 𝕜) * M)) mm.c * ffProd (-(((T.dA : ℕ) : 𝕜) * N)) mm.d) := by
  obtain ⟨hcu, hdv, hwt, hdvd⟩ := monoWF_spec hwf
  have hk : ((kappa (facN w) mm : ℤ) : 𝕜)
      = (((mm.zp : ℤ) - (mm.zn : ℤ) : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) := by
    rw [kappa, Int.cast_mul, Int.cast_natCast]
  have hdiv : ((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
      * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) = (w.factorial : 𝕜) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← facProd_append, hdvd, facN_eq]
  rw [monoLeadG, hk, ← hdiv, ← hcu, ← hdv]
  calc (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * (mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) M)).prod
          * (mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) N)).prod
          * (((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
            * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜))
      = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * (((mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) M)).prod
              * ((facProd mm.c : ℕ) : 𝕜))
            * ((mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) N)).prod
              * ((facProd mm.d : ℕ) : 𝕜))) := by ring
    _ = _ := by
          rw [prod_jetCoG, prod_jetCoG]
          ring

/-- The falling-factorial identity applied to one `B_k`, in the general normalisation:
`C · jetLeadG · w!` is exactly the integer `monoSpecG` carries — no residual `(−2)^w`. -/
lemma jetLeadG_eq {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) (C : ℤ) {m n : ℕ} :
    ((C : ℤ) : 𝕜) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt * (c.w.factorial : 𝕜)
      = ((monoSpecG (facN c.w) S T jt.u jt.v C (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
  obtain ⟨hA1, -, -, -, -, -, -⟩ := sideOK_spec hS
  obtain ⟨hB1, -, -, -, -, -, -⟩ := sideOK_spec hT
  have hA0 : ((S.dA : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB0 : ((T.dA : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set KA : 𝕜 := -(((S.cLead : ℤ) : 𝕜) * ((S.dA : ℕ) : 𝕜)⁻¹) with hKA
  set KB : 𝕜 := -(((T.cLead : ℤ) : 𝕜) * ((T.dA : ℕ) : 𝕜)⁻¹) with hKB
  -- left-hand side, monomial by monomial
  have hL : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (monoLeadG S T (m : 𝕜) (n : 𝕜))).sum * (c.w.factorial : 𝕜)
        = KA ^ jt.u * KB ^ jt.v
          * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * (ffProd (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) mm.c
                * ffProd (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      rw [List.map_cons, List.sum_cons, add_mul, ih (fun x hx => h x (by simp [hx])),
        monoLeadG_eq (S := S) (T := T) (h mm (by simp)), List.map_cons, List.sum_cons]
      rw [← hKA, ← hKB]
      ring
  -- right-hand side, monomial by monomial
  have hR : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      ((C : ℤ) : 𝕜) * (KA ^ jt.u * KB ^ jt.v)
          * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * ((-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) ^ natSum mm.c
                * (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) ^ natSum mm.d))).sum
        = ((monoSpecG (facN c.w) S T jt.u jt.v C (m : ℤ) (n : ℤ) ms : ℤ) : 𝕜) := by
    intro ms
    induction ms with
    | nil => intro _; simp [monoSpecG]
    | cons mm ms ih =>
      intro h
      obtain ⟨hcu, hdv, -, -⟩ := monoWF_spec (h mm (by simp))
      obtain ⟨hc1, hd1⟩ := monoWF_labels (h mm (by simp))
      have hcge : jt.u ≤ natSum mm.c := by
        have := length_le_natSum mm.c fun i hi => hc1 i hi
        omega
      have hdge : jt.v ≤ natSum mm.d := by
        have := length_le_natSum mm.d fun i hi => hd1 i hi
        omega
      have hsplitA : (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) ^ natSum mm.c
          = (-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u) * (-((S.dA : ℕ) : 𝕜)) ^ jt.u
            * (m : 𝕜) ^ natSum mm.c := by
        rw [← pow_add, Nat.sub_add_cancel hcge]
        rw [show (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) = (-((S.dA : ℕ) : 𝕜)) * (m : 𝕜) from by ring,
          mul_pow]
      have hsplitB : (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) ^ natSum mm.d
          = (-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v) * (-((T.dA : ℕ) : 𝕜)) ^ jt.v
            * (n : 𝕜) ^ natSum mm.d := by
        rw [← pow_add, Nat.sub_add_cancel hdge]
        rw [show (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) = (-((T.dA : ℕ) : 𝕜)) * (n : 𝕜) from by ring,
          mul_pow]
      have hKAp : KA ^ jt.u * (-((S.dA : ℕ) : 𝕜)) ^ jt.u = ((S.cLead : ℤ) : 𝕜) ^ jt.u := by
        rw [← mul_pow, hKA]
        congr 1
        field_simp
      have hKBp : KB ^ jt.v * (-((T.dA : ℕ) : 𝕜)) ^ jt.v = ((T.cLead : ℤ) : 𝕜) ^ jt.v := by
        rw [← mul_pow, hKB]
        congr 1
        field_simp
      have hmc : ((monoCoefG (facN c.w) S T jt.u jt.v C mm : ℤ) : 𝕜)
          = ((C : ℤ) : 𝕜) * ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * ((S.cLead : ℤ) : 𝕜) ^ jt.u * ((T.cLead : ℤ) : 𝕜) ^ jt.v
            * (-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u)
            * (-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v) := by
        rw [monoCoefG, kappa]
        push_cast
        ring
      rw [List.map_cons, List.sum_cons, monoSpecG, mul_add,
        ih (fun x hx => h x (by simp [hx])), Int.cast_add]
      congr 1
      push_cast [hmc, hsplitA, hsplitB]
      rw [show (((C : ℤ) : 𝕜) * (KA ^ jt.u * KB ^ jt.v))
            * (((kappa (facN c.w) mm : ℤ) : 𝕜)
              * ((-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u) * (-((S.dA : ℕ) : 𝕜)) ^ jt.u
                  * (m : 𝕜) ^ natSum mm.c
                * ((-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v) * (-((T.dA : ℕ) : 𝕜)) ^ jt.v
                  * (n : 𝕜) ^ natSum mm.d)))
          = (KA ^ jt.u * (-((S.dA : ℕ) : 𝕜)) ^ jt.u) * (KB ^ jt.v * (-((T.dA : ℕ) : 𝕜)) ^ jt.v)
            * (((C : ℤ) : 𝕜) * ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * (-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u)
              * (-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v)
              * ((n : 𝕜) ^ natSum mm.d * (m : 𝕜) ^ natSum mm.c)) from by ring,
        hKAp, hKBp]
      ring
  have hfinal := hR jt.ms hwf
  rw [← descJet_sound (R := 𝕜) hdesc (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜)))
    (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜)))] at hfinal
  rw [jetLeadG, ← hfinal]
  linear_combination ((C : ℤ) : 𝕜) * hL jt.ms hwf

/-! ## The row bookkeeping -/

/-- **The row hypothesis**: every row either lies in the main class `(I, J)` or contributes a term
of strictly smaller degree at infinity. -/
def GroupOKG (S T : SideG) (I J : ℤ) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs,
    ((m : ℤ) * I + (n : ℤ) * J
        ≤ (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b)
      ∧ ((m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b = (m : ℤ) * I + (n : ℤ) * J →
          sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J)

/-- `GroupOKG` for every group of the certificate. -/
def RowsOKG (c : Cert) (S T : SideG) (I J : ℤ) (m n : ℕ) : Prop :=
  ∀ k : ℕ, GroupOKG S T I J m n (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k [])

theorem slackG_of_rowsOKG {c : Cert} {S T : SideG} {I J : ℤ} {m n : ℕ}
    (h : RowsOKG c S T I J m n) : SlackG c S T I J m n := fun k r hr => (h k r hr).1

/-- **`RowsOKG` at a slope strictly inside the range**, from the `Bool` slack check. -/
theorem rowsOKG_of_slackOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (hwf : certWFG c = true) (h : slackOKG c S T ln ld hn hd I J = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hn * (m : ℤ)) :
    RowsOKG c S T I J m n := by
  obtain ⟨-, -, hlen, -⟩ := certWFG_spec hwf
  intro k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  refine ⟨slack_soundG h (mem_rowClassesG S T hlen k hr) hm0 hlo.le hhi.le, fun heq => ?_⟩
  exact slack_eqG h (mem_rowClassesG S T hlen k hr) hm0 hlo hhi heq

/-- The leading coefficient of the row part of `J`, over one group. -/
def rowsLeadG (S T : SideG) (I J : ℤ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J then
        (((r.cp : ℤ) - r.cn : ℤ) : 𝕜) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
          * (jetLeadG S T M N jt * ((lam ^ S.dA)⁻¹) ^ jt.u * ((mu ^ T.dA)⁻¹) ^ jt.v)
      else 0) + rowsLeadG S T I J M N lam mu jt rs

/-- The leading coefficient of the row part of `J`, over all groups. -/
def classLeadG (S T : SideG) (I J : ℤ) (M N lam mu : 𝕜) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss =>
      rowsLeadG S T I J M N lam mu jt rs + classLeadG S T I J M N lam mu js rss

/-- The degree at infinity of the prefactor `∏_i (f − v_i)^{e_i}`. -/
def preDegG (S T : SideG) (m n : ℕ) : ℤ := (m : ℤ) * S.pre + (n : ℤ) * T.pre

private lemma rowsLeadG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupOKG S T I J m n jt rs →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜)
          * f ^ (S.str * r.a) * g ^ (T.str * r.b) * jetSumG S T f g jt)).sum)
  | [], _ => by
      rw [rowsLeadG]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadG]
    have hrest := rowsLeadG_aux hS hT hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
    have hjs := jetSumG_leadInf hS hT hm hn hlam hmu hf hg hwf
    have hfa : LeadInf ((S.str : ℤ) * (r.a : ℤ) * (m : ℤ)) (lam ^ (S.str * r.a))
        (f ^ (S.str * r.a)) := by
      have := hf.pow (S.str * r.a)
      rwa [show (((S.str * r.a : ℕ)) : ℤ) * (m : ℤ) = (S.str : ℤ) * (r.a : ℤ) * (m : ℤ) from by
        push_cast; ring] at this
    have hgb : LeadInf ((T.str : ℤ) * (r.b : ℤ) * (n : ℤ)) (mu ^ (T.str * r.b))
        (g ^ (T.str * r.b)) := by
      have := hg.pow (T.str * r.b)
      rwa [show (((T.str * r.b : ℕ)) : ℤ) * (n : ℤ) = (T.str : ℤ) * (r.b : ℤ) * (n : ℤ) from by
        push_cast; ring] at this
    have hterm := ((leadInf_intCast (𝕜 := 𝕜) ((r.cp : ℤ) - r.cn)).mul hfa).mul hgb |>.mul hjs
    have hDr : (0 + (S.str : ℤ) * (r.a : ℤ) * (m : ℤ) + (T.str : ℤ) * (r.b : ℤ) * (n : ℤ))
          + (-((S.dA : ℤ) * (m : ℤ)) * (jt.u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (jt.v : ℤ)
            - (c.w : ℤ))
        = (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
          - (((m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b)
            - ((m : ℤ) * I + (n : ℤ) * J)) := by
      rw [sideI, sideI, preDegG]
      ring
    rw [hDr] at hterm
    obtain ⟨hslk, hmain⟩ := hG r (by simp)
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · have heq : (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
          = (m : ℤ) * I + (n : ℤ) * J := by rw [hc.1, hc.2]
      rw [heq, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (m : ℤ) * I + (n : ℤ) * J
          < (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b := by
        rcases lt_or_eq_of_le hslk with h | h
        · exact h
        · exact absurd (hmain h.symm) hc
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupOKG S T I J m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSumG S T f g (rss.getD k []) * jetSumG S T f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadG_aux hS hT hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs)
        (rowSumG S T f g rs * jetSumG S T f g jt) := by
      rw [rowSumG, sum_map_mul_rightG]
      exact rowsLeadG_aux hS hT hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLeadG, add_comm (rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

/-! ## The prefactor -/

private lemma preG_leadInf_aux {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) : ∀ l : List (Int × Int × Nat),
      LeadInf ((natSum (l.map (fun x => x.2.2)) : ℤ) * (m : ℤ))
        (lam ^ natSum (l.map (fun x => x.2.2)))
        ((l.map (fun x => (f - ((x.1 : Int) : RatFunc 𝕜)) ^ x.2.2)).prod)
  | [] => by
      simp only [List.map_nil, List.prod_nil, natSum, Nat.cast_zero, zero_mul, pow_zero]
      simpa using leadInf_C (𝕜 := 𝕜) 1
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, natSum]
    have h1 : LeadInf (((x.2.2 : ℕ) : ℤ) * (m : ℤ)) (lam ^ x.2.2)
        ((f - ((x.1 : Int) : RatFunc 𝕜)) ^ x.2.2) :=
      (leadInf_sub_intCast hm hf x.1).pow x.2.2
    have h2 := h1.mul (preG_leadInf_aux hm hf l)
    rwa [show ((x.2.2 : ℕ) : ℤ) * (m : ℤ)
            + ((natSum (l.map (fun y => y.2.2)) : ℕ) : ℤ) * (m : ℤ)
          = (((x.2.2 + natSum (l.map (fun y => y.2.2)) : ℕ)) : ℤ) * (m : ℤ) from by
        push_cast; ring,
      show lam ^ x.2.2 * lam ^ natSum (l.map (fun y => y.2.2))
          = lam ^ (x.2.2 + natSum (l.map (fun y => y.2.2))) from (pow_add lam _ _).symm] at h2

/-- The prefactor `∏_i (f − v_i)^{e_i}` has a pole of order `S.pre · m` at infinity with leading
coefficient `λ^{S.pre}`. -/
theorem preG_leadInf {S : SideG} {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) :
    LeadInf ((natSum (levExp S) : ℤ) * (m : ℤ)) (lam ^ natSum (levExp S)) (preG S f) := by
  rw [preG, levExp]
  exact preG_leadInf_aux hm hf S.levs

/-! ## From `classLeadG` to `classPolyG` -/

/-- The exponent collapse `λ^{pre}·λ^{str·a}·(λ^{A})^{−u} = λ^{−i}` with `i = A·u − pre − str·a`
the row's own class.  This is where the row stride and the prefactor degree meet. -/
lemma zpow_collapse {S : SideG} (hpre : (natSum (levExp S) : ℤ) = S.pre) {lam : 𝕜}
    (hlam : lam ≠ 0) (u a : ℕ) :
    lam ^ natSum (levExp S) * lam ^ (S.str * a) * ((lam ^ S.dA)⁻¹) ^ u
      = lam ^ (-(sideI S u a)) := by
  have hz : -(sideI S u a)
      = ((natSum (levExp S) + S.str * a : ℕ) : ℤ) - ((S.dA * u : ℕ) : ℤ) := by
    rw [sideI, ← hpre]
    push_cast
    ring
  rw [show ((lam ^ S.dA)⁻¹) ^ u = (lam ^ (S.dA * u))⁻¹ from by rw [inv_pow, ← pow_mul],
    hz, zpow_sub₀ hlam, zpow_natCast, zpow_natCast, pow_add, div_eq_mul_inv]

private lemma rowsLeadG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs
        = lam ^ (-I) * mu ^ (-J)
          * ((rowsSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) jt rs : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [] => by rw [rowsLeadG, rowsSpecG]; simp
  | r :: rs => by
    have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [rowsLeadG, rowsSpecG, mul_add, rowsLeadG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs]
    push_cast
    rw [mul_add, add_div]
    congr 1
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · have hguard : (sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true := by
        rw [hc.1, hc.2]
        simp
      have hlamp := zpow_collapse hpreS hlam jt.u r.a
      have hmup := zpow_collapse hpreT hmu jt.v r.b
      rw [hc.1] at hlamp
      rw [hc.2] at hmup
      have hjl : ((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
            * (c.w.factorial : 𝕜)
          = ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
              (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
        have hcast : ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ)) : 𝕜) = (r.cp : 𝕜) - (r.cn : 𝕜) := by
          push_cast
          ring
        have hx := jetLeadG_eq (𝕜 := 𝕜) hS hT hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
        rwa [hcast] at hx
      rw [if_pos hc, if_pos hguard, eq_div_iff hfacne]
      calc lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
                * (jetLeadG S T (m : 𝕜) (n : 𝕜) jt * ((lam ^ S.dA)⁻¹) ^ jt.u
                  * ((mu ^ T.dA)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ natSum (levExp S) * lam ^ (S.str * r.a) * ((lam ^ S.dA)⁻¹) ^ jt.u)
              * (mu ^ natSum (levExp T) * mu ^ (T.str * r.b) * ((mu ^ T.dA)⁻¹) ^ jt.v)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-I) * mu ^ (-J)
              * ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
                  (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by rw [hlamp, hmup, hjl]
    · have hguard : ¬ ((sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true) := by
        intro hcon
        simp only [Bool.and_eq_true, beq_iff_eq] at hcon
        exact hc ⟨hcon.1, hcon.2⟩
      rw [if_neg hc, if_neg hguard]
      simp

private lemma classLeadG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu js rss
        = lam ^ (-I) * mu ^ (-J)
          * ((classSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) js rss : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [], rss, _ => by
      rw [show classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      simp
  | jt :: js, [], _ => by
      rw [show classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) (jt :: js) [] = 0 from rfl]
      simp
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadG, classSpecG, mul_add,
      classLeadG_eq hpreS hpreT hS hT hlam hmu js rss (fun x hx => h x (by simp [hx])),
      rowsLeadG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs]
    push_cast
    ring

/-! ## `JvalG`'s leading coefficient at infinity -/

private lemma ne_zero_of_ordInfG {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

/-- **The leading coefficient of the general-format `J` at infinity**:

  `J = λ^{−I} μ^{−J} · P^h(m, n)/w! · t^{−(mI+nJ)−w} + (lower order)`,
  `P = JSP773.TriD.classPolyG c S T I J`.

There is no leftover `(−2)^w`: the general per-monomial constant `C^u E^v (−A)^{Σc−u}(−B)^{Σr−v}`
of `monoCoefG` already carries it. -/
theorem leadInf_JvalG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hrows : RowsOKG c S T I J m n) :
    LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ))
      (lam ^ (-I) * mu ^ (-J)
        * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜))
      (JvalG S T c f g) := by
  obtain ⟨-, -, -, -, -, hpreS, -⟩ := sideOK_spec hS
  obtain ⟨-, -, -, -, -, hpreT, -⟩ := sideOK_spec hT
  obtain ⟨hw1, ho1, hlen, hjets⟩ := certWFG_spec hwf
  obtain ⟨-, -, -, hpreS', -, -, -⟩ := sideOK_spec hS
  obtain ⟨-, -, -, hpreT', -, -, -⟩ := sideOK_spec hT
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDegG S T m n)
      (lam ^ natSum (levExp S) * mu ^ natSum (levExp T)) (preG S f * preG T g) := by
    have h1 := (preG_leadInf (S := S) hm hf).mul (preG_leadInf (S := T) hn hg)
    rwa [show ((natSum (levExp S) : ℤ) * (m : ℤ)) + ((natSum (levExp T) : ℤ) * (n : ℤ))
        = preDegG S T m n from by rw [preDegG, ← hpreS', ← hpreT']; ring] at h1
  have hsum := classLeadG_aux hS hT hm hn hlam hmu hf hg c.jets c.rows hlen hjets hrows
  have hall := hpre.mul hsum
  rw [show preDegG S T m n
      + (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
      = -((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) from by ring] at hall
  rw [JvalG]
  rw [show lam ^ (-I) * mu ^ (-J)
        * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜)
      = lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
        * classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [classLeadG_eq hpreS' hpreT' hS hT hlam hmu c.jets c.rows
      (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩), ph_classPolyG hwf, classValG]

/-- **`J ≠ 0` for the general format**, main class `(I, J)`: the hypothesis the general exclusion
theorems need, at any slope where the row bookkeeping holds (i.e. strictly inside a range, by
`rowsOKG_of_slackOKG`) and the class polynomial does not vanish (by
`classPolyG_ne_zero_of_norootOKG`). -/
theorem JvalG_ne_zero (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hrows : RowsOKG c S T I J m n)
    (hP : ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) ≠ 0) :
    JvalG S T c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInfG hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInfG hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_JvalG c S T I J hS hT hwf hdesc hm hn hlam hmu hfl hgl hrows).ne_zero ?_
  have hPk : ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hz1 : (lam ^ (-I)) ≠ 0 := zpow_ne_zero _ hlam
  have hz2 : (mu ^ (-J)) ≠ 0 := zpow_ne_zero _ hmu
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hz1 hz2) hPk) hfac

/-- **The capstone for an interior slope**: `J ≠ 0` from `Bool` checks alone.  Everything the data
layer has to produce is a `decide +kernel` replay — `sideOK` for the two sides, `certWFG`,
`certDescOK`, `slackOKG` and `norootOKG` — plus the slope inequalities `L < ρ < H`.  This covers
every slope strictly inside a range; a *closed* endpoint needs the tie-group route of
`JSP773/TriC8Lead.lean`, which is the one piece of the general chain still owed. -/
theorem JvalG_ne_zero_interior (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (hS : sideOK S = true) (hT : sideOK T = true) (hwf : certWFG c = true)
    (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootOKG c S T ln ld hnum hd I J = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact JvalG_ne_zero c S T I J hS hT hwf hdesc hm hn hfinf hginf
    (rowsOKG_of_slackOKG hwf hslk hm hlo hhi)
    (classPolyG_ne_zero_of_norootOKG hnr hm0 hlo.le hhi.le)

#print axioms JvalG_ne_zero_interior
#print axioms jetSumG_leadInf
#print axioms preG_leadInf
#print axioms leadInf_JvalG
#print axioms JvalG_ne_zero
#print axioms rowsOKG_of_slackOKG

end JSP773.TriD

end
