import JSP773.TriC6Fact
import JSP773.TriC2Val
import JSP773.TriC3Sound

/-!
# Appendix C (k = ℓ = 3): `J ≠ 0` (plan_C §1.6, task T12 + T13)

This is the `hJne` of `JSP773.TriC2.exclusion_onePole` / `exclusion_twoPole`.  The two missing
pieces of plan_C §1.6 are supplied by `JSP773.TriC6Fact` (the leading-coefficient layer `LeadInf`
over `JSP773.RF`, and the soundness of the per-`B_k` falling-factorial check `descOK`); this file
puts them together with the already proved `JSP773.TriC3` layer.

## The computation

At a pole of order `m` of `f` and `n` of `g` at infinity, with leading coefficients `λ`, `μ`:

* `ℓ_f = 2mλ^{−2} t^{−2m−1} + …`, hence `F_i = −λ^{−2}(−2m)_i/(i−1)! · t^{−2m−i} + …`
  (`JSP773.TriC6.jet_leadInf`);
* a monomial `z ∏_{ν∈c}F_ν ∏_{ν∈d}G_ν` of `B_k` therefore has degree `−2mu − 2nv − w` — uniform
  in the monomial, because `|c| = u`, `|d| = v` and `Σc + Σd = w` (`certWF3`) — and leading
  coefficient `z (−1)^{u+v} λ^{−2u} μ^{−2v} ∏(−2m)_ν ∏(−2n)_ν / ∏(ν−1)!`;
* a row `(a, b, k, C)` contributes at degree `−m·I − n·J′ − w` with
  `I = 2u − 2a − s − 2A`, `J′ = 2v − 2b − t₀ − 2B`.  The slack inequality (`JSP773.TriC3.slack_main`)
  says this is `≤ m − n − w`, with equality only for the main class `(−1, 1)` at an interior slope
  (`slack_eq`);
* on the main class the powers of `λ`, `μ` collapse to `λ μ^{−1}`, and the **falling-factorial
  identity** `descJet_sound` replaces `∏(−2m)_ν ∏(−2n)_ν` by `(−2)^w m^{Σc} n^{Σd}`, which is
  exactly what `JSP773.TriC3.classPoly` stores.  The outcome is

    `J = λ μ^{−1} (−2)^w P^h(m, n)/w! · t^{−w−(n−m)} + …`,  `P = classPoly c (−1) 1`

  (`leadInf_Jval`), and `JSP773.TriC3.classPoly_ne_zero_of_norootOK` makes it nonzero
  (`Jval_ne_zero_of_cert`).

## What is covered

`Jval_ne_zero_of_cert` is parametric in the certificate and in the slope range `[ln/ld, hn/hd]`:
it needs `slackOK`, `norootOK` and `certDescOK` for that certificate, and a slope **strictly
inside** the range.  With `JSP773.Cert.TriC6Desc{Low,High,Middle}` (`decide +kernel`) and the
existing `JSP773.TriC3{,Low}` replays this covers

* `triple-low`: every `ρ ∈ (1, 5/4)`;
* `triple-high`: every `ρ ∈ (4/3, 3/2)`;
* `triple-middle`: every `ρ ∈ (5/4, 4/3)`, *once* `slackOK certMiddle 5 4 4 3 (-1) 1` and
  `norootOK certMiddle 5 4 4 3 (-1) 1` are replayed (`certDescOK certMiddle` is replayed here).

The two **closed endpoints** `ρ = 5/4` and `ρ = 4/3` of `triple-middle` are *not* covered: there
several `(I, J′)` classes tie for the leading degree and the non-main ones cancel only in the sum,
which is `JSP773.TriC3.endsOK` / `ends_sound`.  `leadInf_Jval` takes the row hypothesis as
`RowsOK` (each row is either in the main class or strictly lower), so an `ends`-based variant can
be slotted in without touching anything below it.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC6

open Polynomial JSP773.TriC0 JSP773.TriC3 JSP773.TriC2

/-! ## Small bridges between the data layer and `Mathlib` -/

lemma natSum_eq : ∀ l : List ℕ, natSum l = l.sum
  | [] => rfl
  | i :: l => by rw [natSum, List.sum_cons, natSum_eq l]

lemma facN_eq : ∀ n : ℕ, facN n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [facN, Nat.factorial_succ, facN_eq n]

lemma facProd_append : ∀ (l l' : List ℕ), facProd (l ++ l') = facProd l * facProd l'
  | [], l' => by rw [List.nil_append, facProd, one_mul]
  | i :: l, l' => by
    rw [List.cons_append, facProd, facProd, facProd_append l l', mul_assoc]

/-- The label bounds that `monoWF` checks but `monoWF_spec` does not export; `jet f 0` is junk, so
`1 ≤ i` is needed. -/
lemma monoWF_labels {w o u v fw : ℕ} {m : Mono} (h : monoWF w o u v fw m = true) :
    (∀ i ∈ m.c, 1 ≤ i) ∧ (∀ i ∈ m.d, 1 ≤ i) := by
  rw [monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨fun i hi => ((by simpa using h.1.1.2 i hi : 1 ≤ i ∧ i ≤ o)).1,
    fun i hi => ((by simpa using h.1.2 i hi : 1 ≤ i ∧ i ≤ o)).1⟩

lemma Iv_eq_rowI (c : Cert) (u a : ℕ) : Iv c u a = rowI c u a := rfl

lemma Jv_eq_rowJ (c : Cert) (v b : ℕ) : Jv c v b = rowJ c v b := rfl

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma sum_map_mul_right {α : Type*} (φ : α → RatFunc 𝕜) (J : RatFunc 𝕜) : ∀ l : List α,
    (l.map φ).sum * J = (l.map (fun r => φ r * J)).sum
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, sum_map_mul_right φ J l, List.map_cons,
      List.sum_cons]

/-! ## One monomial of a `B_k` -/

/-- The leading coefficient of one monomial of a `B_k` at infinity, with the factor
`λ^{−2u} μ^{−2v}` stripped off: `z ∏_{ν∈c}(−(−2M)_ν/(ν−1)!) ∏_{ν∈d}(−(−2N)_ν/(ν−1)!)`. -/
def monoLead (M N : 𝕜) (mm : Mono) : 𝕜 :=
  (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * (mm.c.map (jetCo M)).prod * (mm.d.map (jetCo N)).prod

/-- `B_k`'s leading coefficient, with `λ^{−2u} μ^{−2v}` stripped off. -/
def jetLead (M N : 𝕜) (jt : Jet) : 𝕜 := (jt.ms.map (monoLead M N)).sum

lemma jetMono_leadInf {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} {mm : Mono} (hwf : monoWF w o u v fw mm = true) :
    LeadInf (-2 * (m : ℤ) * (u : ℤ) - 2 * (n : ℤ) * (v : ℤ) - (w : ℤ))
      (monoLead (m : 𝕜) (n : 𝕜) mm * ((lam ^ 2)⁻¹) ^ u * ((mu ^ 2)⁻¹) ^ v)
      (jetMono f g mm) := by
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec hwf
  obtain ⟨hc1, hd1⟩ := monoWF_labels hwf
  have hcf : LeadInf ((mm.c.map (fun (i : ℕ) => -2 * (m : ℤ) - (i : ℤ))).sum)
      ((mm.c.map (fun (i : ℕ) => jetCo (m : 𝕜) i * (lam ^ 2)⁻¹)).prod)
      ((mm.c.map (jet f)).prod) :=
    leadInf_listProd _ _ _ mm.c fun i hi => jet_leadInf hm (hc1 i hi) hlam hf
  have hdg : LeadInf ((mm.d.map (fun (i : ℕ) => -2 * (n : ℤ) - (i : ℤ))).sum)
      ((mm.d.map (fun (i : ℕ) => jetCo (n : 𝕜) i * (mu ^ 2)⁻¹)).prod)
      ((mm.d.map (jet g)).prod) :=
    leadInf_listProd _ _ _ mm.d fun i hi => jet_leadInf hn (hd1 i hi) hmu hg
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
  have hdeg : (0 : ℤ) + (-2 * (m : ℤ) * (u : ℤ) - ((mm.c.sum : ℕ) : ℤ))
      + (-2 * (n : ℤ) * (v : ℤ) - ((mm.d.sum : ℕ) : ℤ))
      = -2 * (m : ℤ) * (u : ℤ) - 2 * (n : ℤ) * (v : ℤ) - (w : ℤ) := by
    linarith
  rw [jetMono, monoLead, ← hdeg,
    show (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * (mm.c.map (jetCo (m : 𝕜))).prod
          * (mm.d.map (jetCo (n : 𝕜))).prod * ((lam ^ 2)⁻¹) ^ u * ((mu ^ 2)⁻¹) ^ v
        = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * ((mm.c.map (jetCo (m : 𝕜))).prod * ((lam ^ 2)⁻¹) ^ u)
          * ((mm.d.map (jetCo (n : 𝕜))).prod * ((mu ^ 2)⁻¹) ^ v) from by ring]
  exact hall

/-! ## One `B_k` -/

private lemma jetSum_aux {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF w o u v fw mm = true) →
      LeadInf (-2 * (m : ℤ) * (u : ℤ) - 2 * (n : ℤ) * (v : ℤ) - (w : ℤ))
        ((ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((lam ^ 2)⁻¹) ^ u * ((mu ^ 2)⁻¹) ^ v)
        ((ms.map (jetMono f g)).sum)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil, zero_mul]
      exact leadInf_zero _
  | mm :: ms, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := jetMono_leadInf hm hn hlam hmu hf hg (h mm (by simp))
    have h2 := jetSum_aux hm hn hlam hmu hf hg ms fun x hx => h x (by simp [hx])
    have := h1.add h2
    convert this using 2
    ring

lemma jetSum_leadInf {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o fw : ℕ} {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF w o jt.u jt.v fw mm = true) :
    LeadInf (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (w : ℤ))
      (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      (jetSum f g jt) := by
  rw [jetSum, jetLead]
  exact jetSum_aux hm hn hlam hmu hf hg jt.ms hwf

/-! ## The row bookkeeping -/

/-- The degree at infinity of the prefactor `f^s g^{t₀} (f²−1)^A (g²−1)^B`. -/
def preDeg (c : Cert) (m n : ℕ) : ℤ :=
  (m : ℤ) * (c.s : ℤ) + (n : ℤ) * (c.t0 : ℤ) + 2 * (m : ℤ) * (c.A : ℤ) + 2 * (n : ℤ) * (c.B : ℤ)

/-- **The row hypothesis of plan_C §1.6**, third bullet: every row either lies in the main class
`(−1, 1)` or contributes a term of *strictly* smaller degree at infinity.  At an interior slope
this is `JSP773.TriC3.slack_main` + `slack_eq` (`rowsOK_of_slackOK`). -/
def GroupOK (c : Cert) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs, ((n : ℤ) - (m : ℤ) ≤ (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b)
    ∧ ((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ) →
        Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1)

/-- `GroupOK` for every group of the certificate. -/
def RowsOK (c : Cert) (m n : ℕ) : Prop :=
  ∀ k : ℕ, GroupOK c m n (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k [])

theorem slackOK_of_rowsOK {c : Cert} {m n : ℕ} (h : RowsOK c m n) : SlackOK c m n := by
  intro k r hr
  exact (h k r hr).1

/-- The leading coefficient of the row part of `J`, as a recursion over one group of the
certificate: only the rows of the main class `(−1, 1)` contribute. -/
def rowsLead (c : Cert) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1 then
        (((r.cp : ℤ) - r.cn : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
          * (jetLead M N jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      else 0) + rowsLead c M N lam mu jt rs

/-- The leading coefficient of the row part of `J`, over all groups; mirrors
`JSP773.TriC3.classSpec`. -/
def classLead (c : Cert) (M N lam mu : 𝕜) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsLead c M N lam mu jt rs + classLead c M N lam mu js rss

private lemma rowsLead_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupOK c m n jt rs →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)
          * jetSum f g jt)).sum)
  | [], _ => by
      rw [rowsLead]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLead]
    have hrest := rowsLead_aux hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
    -- the degree of this row's term
    have hjs := jetSum_leadInf hm hn hlam hmu hf hg hwf
    have hfa : LeadInf (2 * (r.a : ℤ) * (m : ℤ)) (lam ^ (2 * r.a)) (f ^ (2 * r.a)) := by
      have := hf.pow (2 * r.a)
      rwa [show (((2 * r.a : ℕ)) : ℤ) * (m : ℤ) = 2 * (r.a : ℤ) * (m : ℤ) from by push_cast; ring]
        at this
    have hgb : LeadInf (2 * (r.b : ℤ) * (n : ℤ)) (mu ^ (2 * r.b)) (g ^ (2 * r.b)) := by
      have := hg.pow (2 * r.b)
      rwa [show (((2 * r.b : ℕ)) : ℤ) * (n : ℤ) = 2 * (r.b : ℤ) * (n : ℤ) from by push_cast; ring]
        at this
    have hterm := ((leadInf_intCast (𝕜 := 𝕜) ((r.cp : ℤ) - r.cn)).mul hfa).mul hgb |>.mul hjs
    -- `D_r = -(m I + n J') - w - preDeg`
    have hDr : (0 + 2 * (r.a : ℤ) * (m : ℤ) + 2 * (r.b : ℤ) * (n : ℤ))
          + (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (c.w : ℤ))
        = ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
          - (((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b) - ((n : ℤ) - (m : ℤ))) := by
      rw [Iv, Jv, preDeg]
      ring
    rw [hDr] at hterm
    obtain ⟨hslk, hmain⟩ := hG r (by simp)
    by_cases hc : Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1
    · -- main class: the degree is exactly the top one
      have heq : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ) := by
        rw [hc.1, hc.2]; ring
      rw [heq, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · -- a strictly lower term
      have hlt : (n : ℤ) - (m : ℤ) < (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b := by
        rcases lt_or_eq_of_le hslk with h | h
        · exact h
        · exact absurd (hmain h.symm) hc
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLead_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupOK c m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (classLead c (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSum f g (rss.getD k []) * jetSum f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLead c (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLead_aux hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs) (rowSum f g rs * jetSum f g jt) := by
      rw [rowSum, sum_map_mul_right]
      exact rowsLead_aux hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLead, add_comm (rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

/-! ## From the row sum to `classPoly` -/

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : 𝕜) ^ k) * ((-1 : 𝕜) ^ k) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma neg_one_pow_eq_if (k : ℕ) :
    ((-1 : 𝕜) ^ k) = (if k % 2 = 1 then (-1 : 𝕜) else 1) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, if_neg (by simpa using Nat.even_iff.mp he)]
  · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.mp ho)]

/-- `monoLead`, the leading coefficient of one monomial, in terms of the certificate's own
coefficient `κ = z·(w!/∏(ν−1)!)` and the falling factorials of plan_C §1.6. -/
private lemma monoLead_eq {w o u v : ℕ} {mm : Mono} (hwf : monoWF w o u v (facN w) mm = true)
    (M N : 𝕜) :
    monoLead M N mm * ((-1 : 𝕜) ^ (u + v)) * (w.factorial : 𝕜)
      = ((kappa (facN w) mm : ℤ) : 𝕜) * (ffProd (-2 * M) mm.c * ffProd (-2 * N) mm.d) := by
  obtain ⟨hcu, hdv, hwt, hdvd⟩ := monoWF_spec hwf
  have key : ∀ (x : 𝕜) (l : List ℕ),
      (l.map (jetCo x)).prod * (facProd l : 𝕜) = (-1 : 𝕜) ^ l.length * ffProd (-2 * x) l := by
    intro x l
    induction l with
    | nil => simp [ffProd, facProd]
    | cons i l ih =>
      have hfac : (((i - 1).factorial : ℕ) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [List.map_cons, List.prod_cons, facProd, facN_eq, ffProd_cons, List.length_cons, jetCo,
        Nat.cast_mul, pow_succ]
      calc -(ffR (-2 * x) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (l.map (jetCo x)).prod
              * ((((i - 1).factorial : ℕ) : 𝕜) * (facProd l : 𝕜))
          = (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (((i - 1).factorial : ℕ) : 𝕜)
              * (-(ffR (-2 * x) i)) * ((l.map (jetCo x)).prod * (facProd l : 𝕜)) := by ring
        _ = (-(ffR (-2 * x) i)) * ((-1 : 𝕜) ^ l.length * ffProd (-2 * x) l) := by
              rw [inv_mul_cancel₀ hfac, one_mul, ih]
        _ = (-1 : 𝕜) ^ l.length * (-1 : 𝕜) * (ffR (-2 * x) i * ffProd (-2 * x) l) := by ring
  have hk : ((kappa (facN w) mm : ℤ) : 𝕜)
      = (((mm.zp : ℤ) - (mm.zn : ℤ) : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) := by
    rw [kappa, Int.cast_mul, Int.cast_natCast]
  have hdiv : ((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
      * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) = (w.factorial : 𝕜) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← facProd_append, hdvd, facN_eq]
  rw [monoLead, hk, ← hdiv, ← hcu, ← hdv]
  calc (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * (mm.c.map (jetCo M)).prod * (mm.d.map (jetCo N)).prod
          * ((-1 : 𝕜) ^ (mm.c.length + mm.d.length))
          * (((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
            * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜))
      = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * ((-1 : 𝕜) ^ (mm.c.length + mm.d.length)
            * (((mm.c.map (jetCo M)).prod * ((facProd mm.c : ℕ) : 𝕜))
              * ((mm.d.map (jetCo N)).prod * ((facProd mm.d : ℕ) : 𝕜)))) := by ring
    _ = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * (((-1 : 𝕜) ^ (mm.c.length + mm.d.length)
            * (-1 : 𝕜) ^ (mm.c.length + mm.d.length))
            * (ffProd (-2 * M) mm.c * ffProd (-2 * N) mm.d)) := by
          rw [key M mm.c, key N mm.d, pow_add]
          ring
    _ = _ := by
          rw [neg_one_pow_sq]
          ring

/-- **The falling-factorial identity applied to one `B_k`** (plan_C §1.6, second bullet):
`C · jetLead · w! = (−2)^w · monoSpec`, i.e. the leading coefficient a row produces is `(−2)^w/w!`
times the sum that `JSP773.TriC3.classPoly` stores. -/
private lemma jetLead_eq {c : Cert} {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) (C : ℤ) {m n : ℕ} :
    ((C : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt * (c.w.factorial : 𝕜)
      = (-2 : 𝕜) ^ c.w
        * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) C (m : ℤ) (n : ℤ) jt.ms : ℤ)
            : 𝕜) := by
  set T : 𝕜 := (jt.ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
    * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum with hT
  -- left-hand side, monomial by monomial
  have hL : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (c.w.factorial : 𝕜)
        = (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * (ffProd (-2 * (m : 𝕜)) mm.c * ffProd (-2 * (n : 𝕜)) mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      rw [List.map_cons, List.sum_cons, add_mul, add_mul, ih (fun x hx => h x (by simp [hx])),
        monoLead_eq (h mm (by simp)), List.map_cons, List.sum_cons]
  -- right-hand side, monomial by monomial (this is where `Σc + Σd = w` enters)
  have hR : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
          * ((-2 * (m : 𝕜)) ^ natSum mm.c * (-2 * (n : 𝕜)) ^ natSum mm.d))).sum
        = (-2 : 𝕜) ^ c.w * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      obtain ⟨-, -, hwt, -⟩ := monoWF_spec (h mm (by simp))
      rw [List.map_cons, List.sum_cons, ih (fun x hx => h x (by simp [hx])), List.map_cons,
        List.sum_cons, mul_pow, mul_pow, ← hwt, pow_add]
      ring
  -- `monoSpec`, cast into `𝕜`
  have hS : ∀ (ms : List Mono),
      ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) C (m : ℤ) (n : ℤ) ms : ℤ) : 𝕜)
        = ((C : ℤ) : 𝕜) * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum := by
    intro ms
    induction ms with
    | nil => simp [monoSpec]
    | cons mm ms ih =>
      rw [monoSpec, List.map_cons, List.sum_cons]
      push_cast
      rw [ih, monoCoef, kappa, neg_one_pow_eq_if]
      by_cases hb : (jt.u + jt.v) % 2 = 1
      · rw [if_pos hb, if_pos (by simpa using hb)]
        push_cast
        ring
      · rw [if_neg hb, if_neg (by simpa using hb)]
        push_cast
        ring
  have hcomb : (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
      * (c.w.factorial : 𝕜) = (-2 : 𝕜) ^ c.w * T := by
    rw [hL jt.ms hwf, descJet_sound (R := 𝕜) hdesc (-2 * (m : 𝕜)) (-2 * (n : 𝕜)), hR jt.ms hwf]
  rw [jetLead, hS jt.ms, ← hT]
  calc ((C : ℤ) : 𝕜) * (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * (c.w.factorial : 𝕜)
      = ((-1 : 𝕜) ^ (jt.u + jt.v) * (-1 : 𝕜) ^ (jt.u + jt.v))
        * (((C : ℤ) : 𝕜) * (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum
          * (c.w.factorial : 𝕜)) := by rw [neg_one_pow_sq]; ring
    _ = ((C : ℤ) : 𝕜) * ((-1 : 𝕜) ^ (jt.u + jt.v))
        * ((jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (c.w.factorial : 𝕜)) := by ring
    _ = _ := by rw [hcomb]; ring

/-- One group of rows: the leading coefficient of `J` restricted to it. -/
private lemma rowsLead_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) * rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs
        = lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
          * ((rowsSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) jt rs : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [] => by rw [rowsLead, rowsSpec]; simp
  | r :: rs => by
    have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [rowsLead, rowsSpec, mul_add, rowsLead_eq hlam hmu hwf hdesc rs]
    push_cast
    rw [mul_add, add_div]
    congr 1
    by_cases hc : Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1
    · have hguard : (rowI c jt.u r.a == (-1 : ℤ) && rowJ c jt.v r.b == (1 : ℤ)) = true := by
        rw [← Iv_eq_rowI, ← Jv_eq_rowJ, hc.1, hc.2]
        simp
      -- the two exponent identities in `ℕ`
      have hu : 2 * jt.u + 1 = c.s + 2 * c.A + 2 * r.a := by
        have := hc.1
        rw [Iv] at this
        omega
      have hv : 2 * jt.v = (c.t0 + 2 * c.B + 2 * r.b) + 1 := by
        have := hc.2
        rw [Jv] at this
        omega
      have elam : ((lam ^ 2)⁻¹) ^ jt.u = (lam ^ (2 * jt.u))⁻¹ := by rw [inv_pow, ← pow_mul]
      have emu : ((mu ^ 2)⁻¹) ^ jt.v = (mu ^ (2 * jt.v))⁻¹ := by rw [inv_pow, ← pow_mul]
      have hlamp : lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u = lam := by
        rw [← pow_add, elam, ← hu, pow_succ, mul_assoc,
          mul_comm lam ((lam ^ (2 * jt.u))⁻¹), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (2 * jt.u) hlam), one_mul]
      have hmup : mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v = mu⁻¹ := by
        rw [← pow_add, emu, hv, pow_succ, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (c.t0 + 2 * c.B + 2 * r.b) hmu), one_mul]
      have hjl : ((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLead (m : 𝕜) (n : 𝕜) jt
            * (c.w.factorial : 𝕜)
          = (-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
              ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
        have hcast : ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ)) : 𝕜) = (r.cp : 𝕜) - (r.cn : 𝕜) := by
          push_cast
          ring
        have hx := jetLead_eq (𝕜 := 𝕜) hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
        rwa [hcast] at hx
      rw [if_pos hc, if_pos hguard, eq_div_iff hfacne]
      calc lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
                * (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u)
              * (mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLead (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam * mu⁻¹ * ((-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w)
              (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ))
              (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜)) := by rw [hlamp, hmup, hjl]
        _ = _ := by ring
    · have hguard : ¬ ((rowI c jt.u r.a == (-1 : ℤ) && rowJ c jt.v r.b == (1 : ℤ)) = true) := by
        intro hcon
        simp only [Bool.and_eq_true, beq_iff_eq] at hcon
        exact hc ⟨by rw [Iv_eq_rowI]; exact hcon.1, by rw [Jv_eq_rowJ]; exact hcon.2⟩
      rw [if_neg hc, if_neg hguard]
      simp

private lemma classLead_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) * classLead c (m : 𝕜) (n : 𝕜) lam mu js rss
        = lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
          * ((classSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) js rss : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [], rss, _ => by
      rw [show classLead c (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      simp
  | jt :: js, [], _ => by
      rw [show classLead c (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) (jt :: js) [] = 0 from rfl]
      simp
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLead, classSpec, mul_add, classLead_eq hlam hmu js rss
      (fun x hx => h x (by simp [hx])), rowsLead_eq hlam hmu hwf hdesc rs]
    push_cast
    ring

/-! ## `J`'s leading coefficient at infinity -/

private lemma sq_sub_one_leadInf {h : RatFunc 𝕜} {m : ℕ} {a : 𝕜} (hm : 1 ≤ m)
    (hh : LeadInf (m : ℤ) a h) : LeadInf (2 * (m : ℤ)) (a ^ 2) (h ^ 2 - 1) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have h2 : LeadInf (2 * (m : ℤ)) (a ^ 2) (h ^ 2) := by
    have := hh.pow 2
    rwa [show ((2 : ℕ) : ℤ) * (m : ℤ) = 2 * (m : ℤ) from by push_cast; ring] at this
  have hone : RF.InfGE (1 - 2 * (m : ℤ)) (-1 : RatFunc 𝕜) := by
    refine Or.inr ?_
    rw [RF.ordInf_neg, show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
    simp only [Polynomial.natDegree_one, Nat.cast_zero, neg_zero]
    omega
  have := h2.add_lower hone
  rwa [show h ^ 2 + (-1 : RatFunc 𝕜) = h ^ 2 - 1 from by ring] at this

private lemma ne_zero_of_ordInf {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

/-- **The leading coefficient of `J` at infinity** (plan_C §1.6, task T12):

  `J = λ μ^{−1} (−2)^w P^h(m, n)/w! · t^{−w−(n−m)} + (lower order)`,  `P = classPoly c (−1) 1`.

`hrows` is the row hypothesis of plan_C §1.6, third bullet (main class or strictly lower);
`hdesc` is the falling-factorial check of plan_C §1.6, second bullet. -/
theorem leadInf_Jval (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hrows : RowsOK c m n) :
    LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ))
      (lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
        * ((ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  obtain ⟨hw1, ho1, hs1, ht1, hA1, hB1, hlen, hjets⟩ := certWF3_spec hwf
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  -- the prefactor
  have hpre : LeadInf (preDeg c m n) (lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have h1 := hf.pow c.s
    have h2 := hg.pow c.t0
    have h3 := (sq_sub_one_leadInf hm hf).pow c.A
    have h4 := (sq_sub_one_leadInf hn hg).pow c.B
    have := ((h1.mul h2).mul h3).mul h4
    rw [show ((c.s : ℤ) * (m : ℤ) + (c.t0 : ℤ) * (n : ℤ) + (c.A : ℤ) * (2 * (m : ℤ)))
        + (c.B : ℤ) * (2 * (n : ℤ)) = preDeg c m n from by rw [preDeg]; ring,
      show lam ^ c.s * mu ^ c.t0 * (lam ^ 2) ^ c.A * (mu ^ 2) ^ c.B
        = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) from by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring] at this
    exact this
  -- the row part
  have hsum := classLead_aux (f := f) (g := g) (c := c) hm hn hlam hmu hf hg c.jets c.rows
    hlen hjets hrows
  have hall := hpre.mul hsum
  rw [show preDeg c m n + ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
      = (m : ℤ) - (n : ℤ) - (c.w : ℤ) from by ring] at hall
  rw [Jval]
  rw [show lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
        * ((ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜)
      = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
        * classLead c (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [classLead_eq hlam hmu c.jets c.rows (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩),
      ph_classPoly hwf, classVal]

/-- **`J ≠ 0`** (plan_C §1.6 + §1.7): the hypothesis `hJne` of
`JSP773.TriC2.exclusion_onePole` / `exclusion_twoPole`, for a certificate whose
falling-factorial check and row bookkeeping hold and whose class polynomial does not vanish. -/
theorem Jval_ne_zero (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hrows : RowsOK c m n) (hP : ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) ≠ 0) :
    Jval c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInf hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInf hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_Jval c hwf hdesc hm hn hlam hmu hfl hgl hrows).ne_zero ?_
  have h2 : ((-2 : 𝕜)) ^ c.w ≠ 0 := pow_ne_zero _ (by norm_num)
  have hPk : ((ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by
    exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hlam (inv_ne_zero hmu)) h2) hPk) hfac

/-! ## The row hypothesis from the certificate checks -/

private lemma mem_classesGo (c : Cert) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (rowI c (js.getD k ⟨0, 0, []⟩).u r.a, rowJ c (js.getD k ⟨0, 0, []⟩).v r.b)
        ∈ classesGo c js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGo c js rss (by simpa using hlen) k r hr

/-- **The row hypothesis from `slackOK` at an interior slope** (plan_C §1.6, third bullet; tasks
T11 and T12): every row is either in the main class `(−1, 1)` or of strictly smaller degree. -/
theorem rowsOK_of_slackOK {c : Cert} (hlen : c.rows.length = c.jets.length)
    {ln ld hn hd : ℤ} (h : slackOK c ln ld hn hd (-1) 1 = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hn * (m : ℤ)) : RowsOK c m n := by
  intro k r hr
  have hmem : (rowI c (c.jets.getD k ⟨0, 0, []⟩).u r.a,
      rowJ c (c.jets.getD k ⟨0, 0, []⟩).v r.b) ∈ rowClasses c := by
    rw [rowClasses]
    exact mem_classesGo c c.jets c.rows hlen.symm k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · rw [Iv_eq_rowI, Jv_eq_rowJ]
    exact slack_main h hmem hm0 hlo.le hhi.le
  · intro heq
    rw [Iv_eq_rowI, Jv_eq_rowJ] at heq ⊢
    exact slack_eq h hmem hm0 hlo hhi (by linarith)

/-- **`J ≠ 0` from the three certificate checks**, parametric in the certificate and in the slope
range `[ln/ld, hn/hd]`.  The slope must be *strictly inside* the range: at a closed endpoint
several classes tie and `JSP773.TriC3.endsOK` is needed instead (see the module docstring). -/
theorem Jval_ne_zero_of_cert (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {ln ld hn hd : ℤ} (hslk : slackOK c ln ld hn hd (-1) 1 = true)
    (hnr : norootOK c ln ld hn hd (-1) 1 = true) {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hn * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) : Jval c f g ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := certWF3_spec hwf
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact Jval_ne_zero c hwf hdesc hm hn1 hfinf hginf
    (rowsOK_of_slackOK hlen hslk hm hlo hhi)
    (classPoly_ne_zero_of_norootOK hnr hm0 hlo.le hhi.le)

#print axioms descJet_sound
#print axioms jet_leadInf
#print axioms exists_leadInf
#print axioms leadInf_Jval
#print axioms Jval_ne_zero
#print axioms Jval_ne_zero_of_cert

end JSP773.TriC6

end
