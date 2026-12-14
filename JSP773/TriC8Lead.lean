import JSP773.TriC8Group

/-!
# Appendix C (k = ℓ = 3): the leading coefficient at a *tie* slope (plan_C §1.6, fourth bullet)

`JSP773.TriC6.leadInf_Jval` computes the leading coefficient of `J` at infinity under the row
hypothesis `RowsOK` — "every row lies in the main class `(−1, 1)` or has strictly smaller degree".
At a closed endpoint of the slope range that hypothesis is **false**: other classes tie.  This file
is the variant its author left room for: the guard "is in the main class" is replaced by the guard
"attains the top degree", which needs only the slack inequality `JSP773.TriC2.SlackOK`, and the
leading coefficient is read off as

  `λ^{s+2A} μ^{t₀+2B} · classLeadT · w! = (−2)^w · classW c (w!) ψ m n`,
  `ψ i j = if m·i + n·j = n − m then λ^{−i} μ^{−j} else 0`                                     (∗)

with `classW` the class-weighted row sum of `JSP773/TriC8Group.lean` and `λ^{−i}`, `μ^{−j}` as
`zpow`s (the exponents `−I`, `−J′` of a non-main class are of either sign).  On the main class
`λ^{−I} μ^{−J′} = λ μ^{−1}`, which is `JSP773.TriC6.leadInf_Jval`'s prefactor, so (∗) specialises to
it; the point of (∗) is that the tying classes other than the main one are still carried, each with
its own power of `λ`, `μ`, so that `JSP773.TriC3.ends_sound` can kill them *class by class* in
`JSP773/TriC8Ends.lean`.

Everything here is parametric in the certificate and holds at every slope of the **closed** range.

The private lemmas `monoLead_desc`, `jetLead_desc`, `sq_sub_one_leadInf'` and `sum_map_mul_right'`
are the `private` lemmas `monoLead_eq`, `jetLead_eq`, `sq_sub_one_leadInf`, `sum_map_mul_right` of
`JSP773/TriC6Lead.lean` re-proved verbatim: they are class-independent, but a `private` lemma of
another module cannot be used.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC8

open Polynomial JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## Re-proved helpers of `JSP773.TriC6` (there `private`) -/

private lemma sum_map_mul_right' {α : Type*} (φ : α → RatFunc 𝕜) (J : RatFunc 𝕜) : ∀ l : List α,
    (l.map φ).sum * J = (l.map (fun r => φ r * J)).sum
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, sum_map_mul_right' φ J l, List.map_cons,
      List.sum_cons]

private lemma neg_one_pow_sq' (k : ℕ) : ((-1 : 𝕜) ^ k) * ((-1 : 𝕜) ^ k) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma neg_one_pow_eq_if' (k : ℕ) :
    ((-1 : 𝕜) ^ k) = (if k % 2 = 1 then (-1 : 𝕜) else 1) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, if_neg (by simpa using Nat.even_iff.mp he)]
  · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.mp ho)]

private lemma monoLead_desc {w o u v : ℕ} {mm : Mono} (hwf : monoWF w o u v (facN w) mm = true)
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
          rw [neg_one_pow_sq']
          ring

private lemma jetLead_desc {c : Cert} {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) (C : ℤ) {m n : ℕ} :
    ((C : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt * (c.w.factorial : 𝕜)
      = (-2 : 𝕜) ^ c.w
        * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) C (m : ℤ) (n : ℤ) jt.ms : ℤ)
            : 𝕜) := by
  set T : 𝕜 := (jt.ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
    * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum with hT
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
        monoLead_desc (h mm (by simp)), List.map_cons, List.sum_cons]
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
      rw [ih, monoCoef, kappa, neg_one_pow_eq_if']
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
          * (c.w.factorial : 𝕜)) := by rw [neg_one_pow_sq']; ring
    _ = ((C : ℤ) : 𝕜) * ((-1 : 𝕜) ^ (jt.u + jt.v))
        * ((jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (c.w.factorial : 𝕜)) := by ring
    _ = _ := by rw [hcomb]; ring

private lemma sq_sub_one_leadInf' {h : RatFunc 𝕜} {m : ℕ} {a : 𝕜} (hm : 1 ≤ m)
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

/-! ## The tie-guarded leading coefficient -/

/-- The weight of a class at the slope `n/m`: `λ^{−i} μ^{−j}` on the classes that attain the top
degree `−w − (n − m)`, and `0` on the others (plan_C §1.6, third and fourth bullets). -/
def psiTie (m n : ℕ) (lam mu : 𝕜) : ℤ → ℤ → 𝕜 :=
  fun i j => if (m : ℤ) * i + (n : ℤ) * j = (n : ℤ) - (m : ℤ) then lam ^ (-i) * mu ^ (-j) else 0

/-- The leading coefficient of the row part of `J` over one group, with the guard "**attains the
top degree**" in place of `JSP773.TriC6.rowsLead`'s "is in the main class". -/
def rowsLeadT (c : Cert) (m n : ℕ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ) then
        (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
          * (jetLead M N jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      else 0) + rowsLeadT c m n M N lam mu jt rs

/-- `rowsLeadT` over all groups; mirrors `JSP773.TriC6.classLead`. -/
def classLeadT (c : Cert) (m n : ℕ) (M N lam mu : 𝕜) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsLeadT c m n M N lam mu jt rs + classLeadT c m n M N lam mu js rss

/-- The slack inequality of plan_C §1.6 for one group of rows. -/
def GroupSlack (c : Cert) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs, (n : ℤ) - (m : ℤ) ≤ (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b

/-! ### `rowsLeadT` is the leading coefficient -/

private lemma rowsLeadT_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupSlack c m n jt rs →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)
          * jetSum f g jt)).sum)
  | [], _ => by
      rw [rowsLeadT]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadT]
    have hrest := rowsLeadT_aux hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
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
    have hDr : (0 + 2 * (r.a : ℤ) * (m : ℤ) + 2 * (r.b : ℤ) * (n : ℤ))
          + (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (c.w : ℤ))
        = ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
          - (((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b) - ((n : ℤ) - (m : ℤ))) := by
      rw [Iv, Jv, preDeg]
      ring
    rw [hDr] at hterm
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ)
    · rw [hc, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (n : ℤ) - (m : ℤ) < (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b :=
        lt_of_le_of_ne (hG r (by simp)) (Ne.symm hc)
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadT_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupSlack c m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSum f g (rss.getD k []) * jetSum f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadT_aux hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs) (rowSum f g rs * jetSum f g jt) := by
      rw [rowSum, sum_map_mul_right']
      exact rowsLeadT_aux hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLeadT, add_comm (rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

/-! ### From `rowsLeadT` to `classW` -/

private lemma pow_collapse {lam : 𝕜} (hlam : lam ≠ 0) (e u : ℕ) :
    lam ^ e * ((lam ^ 2)⁻¹) ^ u = lam ^ ((e : ℤ) - 2 * (u : ℤ)) := by
  have h2 : (2 : ℤ) * (u : ℤ) = ((2 * u : ℕ) : ℤ) := by push_cast; ring
  rw [inv_pow, ← pow_mul, h2, zpow_sub₀ hlam, zpow_natCast, zpow_natCast, div_eq_mul_inv]

/-- **The leading coefficient of one group's rows, class by class** (plan_C §1.6, second and fourth
bullets): the `λ`, `μ` powers collapse to `λ^{−I} μ^{−J′}` and the falling-factorial identity turns
the jets into the integer sum `JSP773.TriC3.rowsSpec` carries. -/
private lemma rowsLeadT_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * rowsW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) jt rs
  | [] => by rw [rowsLeadT, rowsW]; ring
  | r :: rs => by
    rw [rowsLeadT, rowsW, mul_add, add_mul, rowsLeadT_eq hlam hmu hwf hdesc rs, mul_add]
    congr 1
    simp only [psiTie]
    have hlamp : lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u
        = lam ^ (-(Iv c jt.u r.a)) := by
      rw [← pow_add, pow_collapse hlam]
      congr 1
      rw [Iv]
      push_cast
      ring
    have hmup : mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v
        = mu ^ (-(Jv c jt.v r.b)) := by
      rw [← pow_add, pow_collapse hmu]
      congr 1
      rw [Jv]
      push_cast
      ring
    have hjl : (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
          * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
            ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) :=
      jetLead_desc (𝕜 := 𝕜) hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ)
    · rw [if_pos hc, if_pos hc]
      calc lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
                * (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u)
              * (mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-(Iv c jt.u r.a)) * mu ^ (-(Jv c jt.v r.b))
              * ((-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
                ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜)) := by
              rw [hlamp, hmup, hjl]
        _ = _ := by ring
    · rw [if_neg hc, if_neg hc]
      ring

private lemma classLeadT_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu js rss * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) js rss
  | [], rss, _ => by
      rw [show classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      ring
  | jt :: js, [], _ => by
      rw [show classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) (jt :: js) [] = 0 from rfl]
      ring
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadT, classW, mul_add, add_mul, classLeadT_eq hlam hmu js rss
      (fun x hx => h x (by simp [hx])), rowsLeadT_eq hlam hmu hwf hdesc rs, mul_add]

/-! ## `J`'s leading coefficient at a slope where classes may tie -/

/-- **The leading coefficient of `J` at infinity, with ties allowed** (plan_C §1.6, third and
fourth bullets).  Compare `JSP773.TriC6.leadInf_Jval`: the row hypothesis is only the slack
inequality `SlackOK` (valid on the *closed* range), and the leading coefficient keeps every tying
class, each weighted by its own `λ^{−I} μ^{−J′}`. -/
theorem leadInf_Jval_tie (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hslack : SlackOK c m n) :
    LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ))
      ((-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  obtain ⟨hw1, ho1, hs1, ht1, hA1, hB1, hlen, hjets⟩ := certWF3_spec hwf
  have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDeg c m n) (lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have h1 := hf.pow c.s
    have h2 := hg.pow c.t0
    have h3 := (sq_sub_one_leadInf' hm hf).pow c.A
    have h4 := (sq_sub_one_leadInf' hn hg).pow c.B
    have := ((h1.mul h2).mul h3).mul h4
    rw [show ((c.s : ℤ) * (m : ℤ) + (c.t0 : ℤ) * (n : ℤ) + (c.A : ℤ) * (2 * (m : ℤ)))
        + (c.B : ℤ) * (2 * (n : ℤ)) = preDeg c m n from by rw [preDeg]; ring,
      show lam ^ c.s * mu ^ c.t0 * (lam ^ 2) ^ c.A * (mu ^ 2) ^ c.B
        = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) from by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring] at this
    exact this
  have hsum := classLeadT_aux (f := f) (g := g) (c := c) hm hn hlam hmu hf hg c.jets c.rows
    hlen hjets (fun k => hslack k)
  have hall := hpre.mul hsum
  rw [show preDeg c m n + ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
      = (m : ℤ) - (n : ℤ) - (c.w : ℤ) from by ring] at hall
  rw [Jval]
  rw [show (-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜)
      = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
        * classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [eq_comm, eq_div_iff hfacne]
    exact classLeadT_eq hlam hmu c.jets c.rows (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩)

/-! ## The same computation over an arbitrary main class `(I, J)`

`psiTie` and `leadInf_Jval_tie` above fix the main class at `(−1, 1)`, which is the target
`(I, J)` of the three `triple-*` certificates.  A general invariant-differential identity carries
its own `(I, J)` (the `target` argument of `verify_931_triples.py:infinity`, per identity in
`verify_small.py`), so the whole tie-guarded computation is repeated here with `(I, J)` abstract.
Nothing else changes: the guard is `m·i + n·j = m·I + n·J` instead of `m·i + n·j = n − m`, and the
top degree is `−(m·I + n·J) − w` instead of `m − n − w`.

`(I, J) = (−1, 1)` gives back `psiTie` (`psiTieG_main`), `JSP773.TriC2.SlackOK`
(`slackOKG_main`) and `leadInf_Jval_tie` (`leadInf_Jval_tie_of_general`, whose statement is
`leadInf_Jval_tie`'s verbatim).
-/

/-- `psiTie` with the main class `(I, J)` abstract: `λ^{−i} μ^{−j}` on the classes that attain the
top degree `−(m·I + n·J) − w`, and `0` on the others. -/
def psiTieG (I J : ℤ) (m n : ℕ) (lam mu : 𝕜) : ℤ → ℤ → 𝕜 :=
  fun i j =>
    if (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J then lam ^ (-i) * mu ^ (-j) else 0

/-- `rowsLeadT` with the main class `(I, J)` abstract. -/
def rowsLeadTG (c : Cert) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (m : ℤ) * I + (n : ℤ) * J then
        (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
          * (jetLead M N jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      else 0) + rowsLeadTG c I J m n M N lam mu jt rs

/-- `classLeadT` with the main class `(I, J)` abstract. -/
def classLeadTG (c : Cert) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) :
    List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss =>
      rowsLeadTG c I J m n M N lam mu jt rs + classLeadTG c I J m n M N lam mu js rss

/-- The slack inequality `m·I + n·J ≤ m·i + n·j` for one group of rows. -/
def GroupSlackG (c : Cert) (I J : ℤ) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs,
    (m : ℤ) * I + (n : ℤ) * J ≤ (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b

/-- The slack inequality for the main class `(I, J)`, over the whole certificate.  At
`(I, J) = (−1, 1)` this is `JSP773.TriC2.SlackOK` (`slackOKG_main`). -/
def SlackOKG (c : Cert) (I J : ℤ) (m n : ℕ) : Prop :=
  ∀ k : ℕ, GroupSlackG c I J m n (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k [])

/-! ### `(I, J) = (−1, 1)` -/

lemma psiTieG_main (m n : ℕ) (lam mu : 𝕜) :
    psiTieG (-1) 1 m n lam mu = psiTie m n lam mu := by
  funext i j
  simp only [psiTieG, psiTie]
  by_cases h : (m : ℤ) * i + (n : ℤ) * j = (n : ℤ) - (m : ℤ)
  · rw [if_pos (by linarith : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * (-1) + (n : ℤ) * 1),
      if_pos h]
  · rw [if_neg (fun hx => h (by linarith)), if_neg h]

lemma slackOKG_main (c : Cert) (m n : ℕ) : SlackOKG c (-1) 1 m n ↔ SlackOK c m n := by
  constructor
  · intro h k r hr
    have := h k r hr
    linarith
  · intro h k r hr
    have := h k r hr
    linarith

/-! ### `rowsLeadTG` is the leading coefficient -/

private lemma rowsLeadTG_aux {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupSlackG c I J m n jt rs →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)
          * jetSum f g jt)).sum)
  | [], _ => by
      rw [rowsLeadTG]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadTG]
    have hrest := rowsLeadTG_aux hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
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
    have hDr : (0 + 2 * (r.a : ℤ) * (m : ℤ) + 2 * (r.b : ℤ) * (n : ℤ))
          + (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (c.w : ℤ))
        = (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
          - (((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b)
              - ((m : ℤ) * I + (n : ℤ) * J)) := by
      rw [Iv, Jv, preDeg]
      ring
    rw [hDr] at hterm
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [hc, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (m : ℤ) * I + (n : ℤ) * J
          < (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b :=
        lt_of_le_of_ne (hG r (by simp)) (Ne.symm hc)
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadTG_aux {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupSlackG c I J m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
        (classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSum f g (rss.getD k []) * jetSum f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadTG_aux hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        (rowSum f g rs * jetSum f g jt) := by
      rw [rowSum, sum_map_mul_right']
      exact rowsLeadTG_aux hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLeadTG, add_comm (rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

/-! ### From `rowsLeadTG` to `classW` -/

private lemma rowsLeadTG_eq {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w
            * rowsW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) jt rs
  | [] => by rw [rowsLeadTG, rowsW]; ring
  | r :: rs => by
    rw [rowsLeadTG, rowsW, mul_add, add_mul, rowsLeadTG_eq hlam hmu hwf hdesc rs, mul_add]
    congr 1
    simp only [psiTieG]
    have hlamp : lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u
        = lam ^ (-(Iv c jt.u r.a)) := by
      rw [← pow_add, pow_collapse hlam]
      congr 1
      rw [Iv]
      push_cast
      ring
    have hmup : mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v
        = mu ^ (-(Jv c jt.v r.b)) := by
      rw [← pow_add, pow_collapse hmu]
      congr 1
      rw [Jv]
      push_cast
      ring
    have hjl : (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
          * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
            ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) :=
      jetLead_desc (𝕜 := 𝕜) hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [if_pos hc, if_pos hc]
      calc lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
                * (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u)
              * (mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-(Iv c jt.u r.a)) * mu ^ (-(Jv c jt.v r.b))
              * ((-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
                ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜)) := by
              rw [hlamp, hmup, hjl]
        _ = _ := by ring
    · rw [if_neg hc, if_neg hc]
      ring

private lemma classLeadTG_eq {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu js rss * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w
            * classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) js rss
  | [], rss, _ => by
      rw [show classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      ring
  | jt :: js, [], _ => by
      rw [show classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) (jt :: js) [] = 0
          from rfl]
      ring
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadTG, classW, mul_add, add_mul, classLeadTG_eq hlam hmu js rss
      (fun x hx => h x (by simp [hx])), rowsLeadTG_eq hlam hmu hwf hdesc rs, mul_add]

/-! ### The leading coefficient at a tie slope, main class `(I, J)` -/

/-- **The leading coefficient of `J` at infinity, with ties allowed and the main class `(I, J)`
abstract** (plan_C §1.6, third and fourth bullets; the generalisation of `leadInf_Jval_tie` that
the general endpoint interface of `JSP773/TriC9Ends.lean` is built on).  The row hypothesis is
only the slack inequality for `(I, J)`, which holds on the **closed** slope range, and the leading
coefficient keeps every tying class, each weighted by its own `λ^{−I} μ^{−J′}`. -/
theorem leadInf_Jval_tieG (c : Cert) (I J : ℤ) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) (hslack : SlackOKG c I J m n) :
    LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ))
      ((-2 : 𝕜) ^ c.w
          * classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  obtain ⟨hw1, ho1, hs1, ht1, hA1, hB1, hlen, hjets⟩ := certWF3_spec hwf
  have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDeg c m n) (lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have h1 := hf.pow c.s
    have h2 := hg.pow c.t0
    have h3 := (sq_sub_one_leadInf' hm hf).pow c.A
    have h4 := (sq_sub_one_leadInf' hn hg).pow c.B
    have := ((h1.mul h2).mul h3).mul h4
    rw [show ((c.s : ℤ) * (m : ℤ) + (c.t0 : ℤ) * (n : ℤ) + (c.A : ℤ) * (2 * (m : ℤ)))
        + (c.B : ℤ) * (2 * (n : ℤ)) = preDeg c m n from by rw [preDeg]; ring,
      show lam ^ c.s * mu ^ c.t0 * (lam ^ 2) ^ c.A * (mu ^ 2) ^ c.B
        = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) from by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring] at this
    exact this
  have hsum := classLeadTG_aux (f := f) (g := g) (c := c) (I := I) (J := J) hm hn hlam hmu hf hg
    c.jets c.rows hlen hjets (fun k => hslack k)
  have hall := hpre.mul hsum
  rw [show preDeg c m n + (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
      = -((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) from by ring] at hall
  rw [Jval]
  rw [show (-2 : 𝕜) ^ c.w
        * classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜)
      = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
        * classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [eq_comm, eq_div_iff hfacne]
    exact classLeadTG_eq hlam hmu c.jets c.rows (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩)

/-- **Degeneration at `(I, J) = (−1, 1)`.**  The statement is `leadInf_Jval_tie`'s verbatim; the
proof is one instantiation of `leadInf_Jval_tieG`. -/
theorem leadInf_Jval_tie_of_general (c : Cert) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) (hslack : SlackOK c m n) :
    LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ))
      ((-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  have h := leadInf_Jval_tieG c (-1) 1 hwf hdesc hm hn hlam hmu hf hg
    ((slackOKG_main c m n).mpr hslack)
  rw [psiTieG_main] at h
  rwa [show -((m : ℤ) * (-1) + (n : ℤ) * 1) - (c.w : ℤ) = (m : ℤ) - (n : ℤ) - (c.w : ℤ) from by
    ring] at h

#print axioms leadInf_Jval_tieG
#print axioms leadInf_Jval_tie_of_general

end JSP773.TriC8

end
