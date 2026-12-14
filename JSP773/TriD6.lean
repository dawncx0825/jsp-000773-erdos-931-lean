import JSP773.TriD4

/-!
# The general-format leading coefficient at a *tie* slope, and the closed endpoints

At a closed endpoint of a slope range `JSP773.TriD.RowsOKG` is false — several classes `(i, j)`
attain the top degree `−(mI+nJ)−w` — so `JSP773.TriD.leadInf_JvalG` does not apply and the
endpoint has to be handled one level lower, inside the leading-coefficient computation, where each
tying class is still carried with its own weight `λ^{−i} μ^{−j}`.  This file is the general-format
counterpart of `JSP773/TriC8Group.lean` + `JSP773/TriC8Lead.lean` + the endpoint part of
`JSP773/TriC9Ends.lean`.

* `classWG` and its four peeling lemmas — the class-weighted row sum, with the weight an arbitrary
  function of the class.
* `leadInf_JvalG_tie` — the leading coefficient at a tie slope: the hypothesis is only `SlackG`
  (the closed-range slack), never `RowsOKG`.
* `JvalG_ne_zero_ends` — `J ≠ 0` from `SlackG`, the nonvanishing of the main class polynomial, and
  the **strong** `ends` input (each non-main tying class vanishes separately, which is exactly what
  `JSP773.TriD.ends_soundG` delivers).
* `JvalG_ne_zero_atPoint`, `JvalG_ne_zero_leftClosed` — the two closed-endpoint shapes, from `Bool`
  replays only; together with `JSP773.TriD.JvalG_ne_zero_interior` they cover a single closed slope,
  a half-open range `[L, H)` and an open range `(L, H)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriD

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## The class-weighted row sum -/

/-- The indicator of the class `(I, J)`. -/
def indG (I J : ℤ) : ℤ → ℤ → 𝕜 := fun i j => if i = I ∧ j = J then 1 else 0

/-- The rows of one group, each weighted by `ψ` of its class. -/
def rowsWG (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      ψ (sideI S jt.u r.a) (sideI T jt.v r.b)
          * ((monoSpecG fw S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ)) M N jt.ms : ℤ) : 𝕜)
        + rowsWG S T fw ψ M N jt rs

/-- All rows of the certificate, each weighted by `ψ` of its class. -/
def classWG (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) :
    List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsWG S T fw ψ M N jt rs + classWG S T fw ψ M N js rss

private lemma guard_iffG (S T : SideG) (jt : Jet) (r : Row) (I J : ℤ) :
    (sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J)
      ↔ (sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true := by simp

lemma rowsWG_ind (S T : SideG) (fw : ℕ) (I J M N : ℤ) (jt : Jet) : ∀ rs : List Row,
    rowsWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N jt rs
      = ((rowsSpecG S T fw I J M N jt rs : ℤ) : 𝕜)
  | [] => by rw [rowsWG, rowsSpecG]; simp
  | r :: rs => by
    rw [rowsWG, rowsSpecG, rowsWG_ind S T fw I J M N jt rs]
    simp only [indG]
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · rw [if_pos hc, if_pos ((guard_iffG S T jt r I J).mp hc)]
      push_cast
      ring
    · rw [if_neg hc, if_neg (fun h => hc ((guard_iffG S T jt r I J).mpr h))]
      push_cast
      ring

lemma classWG_ind (S T : SideG) (fw : ℕ) (I J M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      classWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N js rss
        = ((classSpecG S T fw I J M N js rss : ℤ) : 𝕜)
  | [], rss => by
      rw [classWG, show classSpecG S T fw I J M N ([] : List Jet) rss = 0 from rfl]
      simp
  | jt :: js, [] => by
      rw [classWG, show classSpecG S T fw I J M N (jt :: js) ([] : List (List Row)) = 0 from rfl]
      simp
  | jt :: js, rs :: rss => by
    rw [classWG, classSpecG, rowsWG_ind, classWG_ind S T fw I J M N js rss]
    push_cast
    ring

lemma rowsWG_peel (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) (jt : Jet) :
    ∀ rs : List Row,
      rowsWG S T fw ψ M N jt rs
        = rowsWG S T fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N jt rs
          + ψ I J * rowsWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N jt rs
  | [] => by rw [rowsWG, rowsWG, rowsWG]; ring
  | r :: rs => by
    rw [rowsWG, rowsWG, rowsWG, rowsWG_peel S T fw ψ M N I J jt rs]
    simp only [indG]
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · simp only [if_pos hc]
      rw [hc.1, hc.2]
      ring
    · simp only [if_neg hc]
      ring

lemma classWG_peel (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      classWG S T fw ψ M N js rss
        = classWG S T fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N js rss
          + ψ I J * classWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N js rss
  | [], rss => by rw [classWG, classWG, classWG]; ring
  | jt :: js, [] => by rw [classWG, classWG, classWG]; ring
  | jt :: js, rs :: rss => by
    rw [classWG, classWG, classWG, classWG_peel S T fw ψ M N I J js rss,
      rowsWG_peel S T fw ψ M N I J jt rs]
    ring

lemma rowsWG_eq_zero (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) :
    ∀ rs : List Row, (∀ r ∈ rs, ψ (sideI S jt.u r.a) (sideI T jt.v r.b) = 0) →
      rowsWG S T fw ψ M N jt rs = 0
  | [], _ => by rw [rowsWG]
  | r :: rs, h => by
    rw [rowsWG, h r (by simp),
      rowsWG_eq_zero S T fw ψ M N jt rs (fun x hx => h x (by simp [hx]))]
    ring

lemma classWG_eq_zero (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ i j : ℤ, (i, j) ∈ classesGoG S T js rss → ψ i j = 0) →
      classWG S T fw ψ M N js rss = 0
  | [], rss, _ => by rw [classWG]
  | jt :: js, [], _ => by rw [classWG]
  | jt :: js, rs :: rss, h => by
    have h1 : ∀ r ∈ rs, ψ (sideI S jt.u r.a) (sideI T jt.v r.b) = 0 := by
      intro r hr
      refine h _ _ ?_
      rw [classesGoG, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨r, hr, rfl⟩)
    have h2 : ∀ i j : ℤ, (i, j) ∈ classesGoG S T js rss → ψ i j = 0 := by
      intro i j hij
      refine h i j ?_
      rw [classesGoG, List.mem_append]
      exact Or.inr hij
    rw [classWG, rowsWG_eq_zero S T fw ψ M N jt rs h1,
      classWG_eq_zero S T fw ψ M N js rss h2, add_zero]

lemma classWG_peelList (S T : SideG) (fw : ℕ) (M N : ℤ) (js : List Jet) (rss : List (List Row)) :
    ∀ (L : List (ℤ × ℤ)) (ψ : ℤ → ℤ → 𝕜),
      (∀ x ∈ L, ψ x.1 x.2 * classWG S T fw (indG x.1 x.2 : ℤ → ℤ → 𝕜) M N js rss = 0) →
      classWG S T fw ψ M N js rss
        = classWG S T fw (fun i j => if (i, j) ∈ L then 0 else ψ i j) M N js rss
  | [], ψ, _ => by simp
  | x :: L, ψ, h => by
    have hfun :
        (fun i j => if (i, j) ∈ L then (0 : 𝕜) else (if i = x.1 ∧ j = x.2 then 0 else ψ i j))
          = (fun i j => if (i, j) ∈ x :: L then (0 : 𝕜) else ψ i j) := by
      funext i j
      by_cases h1 : (i, j) ∈ L
      · rw [if_pos h1, if_pos (by simp [h1])]
      · by_cases h2 : i = x.1 ∧ j = x.2
        · have hx : (i, j) = x := by
            rw [Prod.ext_iff]
            exact h2
          rw [if_neg h1, if_pos h2, if_pos (by rw [hx]; simp)]
        · have hne : (i, j) ∉ x :: L := by
            rw [List.mem_cons]
            rintro (he | he)
            · rw [Prod.ext_iff] at he
              exact h2 he
            · exact h1 he
          rw [if_neg h1, if_neg h2, if_neg hne]
    have hrec := classWG_peelList S T fw M N js rss L
      (fun i j => if i = x.1 ∧ j = x.2 then (0 : 𝕜) else ψ i j) (by
        intro y hy
        by_cases h2 : y.1 = x.1 ∧ y.2 = x.2
        · simp only [if_pos h2, zero_mul]
        · simpa only [if_neg h2] using h y (by simp [hy]))
    rw [classWG_peel S T fw ψ M N x.1 x.2 js rss, h x (by simp), add_zero, hrec, hfun]

/-! ## The tie weight -/

/-- `λ^{−i} μ^{−j}` on the classes that attain the top degree `−(m·I + n·J) − w`, and `0` on the
others. -/
def psiTieD (I J : ℤ) (m n : ℕ) (lam mu : 𝕜) : ℤ → ℤ → 𝕜 :=
  fun i j =>
    if (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J then lam ^ (-i) * mu ^ (-j) else 0

/-- The leading coefficient of the row part of `J` at a tie slope: every class attaining the top
degree contributes, with its own weight. -/
def rowsLeadTG (S T : SideG) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
            = (m : ℤ) * I + (n : ℤ) * J then
        (((r.cp : ℤ) - r.cn : ℤ) : 𝕜) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
          * (jetLeadG S T M N jt * ((lam ^ S.dA)⁻¹) ^ jt.u * ((mu ^ T.dA)⁻¹) ^ jt.v)
      else 0) + rowsLeadTG S T I J m n M N lam mu jt rs

/-- `rowsLeadTG` over all groups. -/
def classLeadTG (S T : SideG) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) :
    List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss =>
      rowsLeadTG S T I J m n M N lam mu jt rs + classLeadTG S T I J m n M N lam mu js rss

private lemma rowsLeadTG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row),
      (∀ r ∈ rs, (m : ℤ) * I + (n : ℤ) * J
        ≤ (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜)
          * f ^ (S.str * r.a) * g ^ (T.str * r.b) * jetSumG S T f g jt)).sum)
  | [], _ => by
      rw [rowsLeadTG]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadTG]
    have hrest := rowsLeadTG_aux hS hT hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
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
    have hslk := hG r (by simp)
    by_cases hc : (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [hc, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (m : ℤ) * I + (n : ℤ) * J
          < (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b :=
        lt_of_le_of_ne hslk (fun h => hc h.symm)
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadTG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, ∀ r ∈ rss.getD k [], (m : ℤ) * I + (n : ℤ) * J
        ≤ (m : ℤ) * sideI S (js.getD k ⟨0, 0, []⟩).u r.a
          + (n : ℤ) * sideI T (js.getD k ⟨0, 0, []⟩).v r.b) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSumG S T f g (rss.getD k []) * jetSumG S T f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadTG_aux hS hT hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        (rowSumG S T f g rs * jetSumG S T f g jt) := by
      rw [rowSumG, sum_map_mul_rightG]
      exact rowsLeadTG_aux hS hT hm hn hlam hmu hf hg (hwf jt (by simp)) rs
        (by simpa using hG 0)
    rw [classLeadTG, add_comm (rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

/-! ## `classLeadTG` is the class-weighted row sum -/

private lemma rowsLeadTG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs
        = rowsWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) jt rs
          / (c.w.factorial : 𝕜)
  | [] => by rw [rowsLeadTG, rowsWG]; simp
  | r :: rs => by
    have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [rowsLeadTG, rowsWG, mul_add, rowsLeadTG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs,
      add_div]
    congr 1
    have hlamp := zpow_collapse hpreS hlam jt.u r.a
    have hmup := zpow_collapse hpreT hmu jt.v r.b
    have hjl : ((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
          * (c.w.factorial : 𝕜)
        = ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
            (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
      have hcast : ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ)) : 𝕜) = (r.cp : 𝕜) - (r.cn : 𝕜) := by
        push_cast
        ring
      have hx := jetLeadG_eq (𝕜 := 𝕜) hS hT hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
      rwa [hcast] at hx
    by_cases hc : (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [if_pos hc, eq_div_iff hfacne, psiTieD, if_pos hc]
      push_cast
      calc lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
                * (jetLeadG S T (m : 𝕜) (n : 𝕜) jt * ((lam ^ S.dA)⁻¹) ^ jt.u
                  * ((mu ^ T.dA)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ natSum (levExp S) * lam ^ (S.str * r.a) * ((lam ^ S.dA)⁻¹) ^ jt.u)
              * (mu ^ natSum (levExp T) * mu ^ (T.str * r.b) * ((mu ^ T.dA)⁻¹) ^ jt.v)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-(sideI S jt.u r.a)) * mu ^ (-(sideI T jt.v r.b))
              * ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
                  (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by rw [hlamp, hmup, hjl]
    · rw [if_neg hc, psiTieD, if_neg hc]
      simp

private lemma classLeadTG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu js rss
        = classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) js rss
          / (c.w.factorial : 𝕜)
  | [], rss, _ => by
      rw [show classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      simp
  | jt :: js, [], _ => by
      rw [show classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) (jt :: js) []
          = 0 from rfl]
      simp
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadTG, classWG, mul_add,
      classLeadTG_eq hpreS hpreT hS hT hlam hmu js rss (fun x hx => h x (by simp [hx])),
      rowsLeadTG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs, add_div]

/-! ## The leading coefficient at a tie slope -/

/-- **The leading coefficient of `JvalG` at a tie slope.**  Only the closed-range slack `SlackG` is
assumed — not `RowsOKG` — so this applies at a closed endpoint of a range as well. -/
theorem leadInf_JvalG_tie (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hslack : SlackG c S T I J m n) :
    LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ))
      (classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (JvalG S T c f g) := by
  obtain ⟨-, -, -, hpreS, -, -, -⟩ := sideOK_spec hS
  obtain ⟨-, -, -, hpreT, -, -, -⟩ := sideOK_spec hT
  obtain ⟨hw1, ho1, hlen, hjets⟩ := certWFG_spec hwf
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDegG S T m n)
      (lam ^ natSum (levExp S) * mu ^ natSum (levExp T)) (preG S f * preG T g) := by
    have h1 := (preG_leadInf (S := S) hm hf).mul (preG_leadInf (S := T) hn hg)
    rwa [show ((natSum (levExp S) : ℤ) * (m : ℤ)) + ((natSum (levExp T) : ℤ) * (n : ℤ))
        = preDegG S T m n from by rw [preDegG, ← hpreS, ← hpreT]; ring] at h1
  have hsum := classLeadTG_aux hS hT hm hn hlam hmu hf hg c.jets c.rows hlen hjets hslack
  have hall := hpre.mul hsum
  rw [show preDegG S T m n
      + (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
      = -((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) from by ring] at hall
  rw [JvalG]
  rw [show classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜)
      = lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
        * classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from
      (classLeadTG_eq hpreS hpreT hS hT hlam hmu c.jets c.rows
        (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩)).symm]
  exact hall

/-! ## The weighted sum collapses to the main class -/

/-- **`classWG` collapses to the main class `(I, J)`** as soon as every *other* class carried by a
row contributes nothing. -/
theorem classWG_eq_mainG {c : Cert} {S T : SideG} (hwf : certWFG c = true) (I J : ℤ) {m n : ℕ}
    (ψ : ℤ → ℤ → 𝕜)
    (hsupp : ∀ i j : ℤ, (i, j) ∈ rowClassesG c S T → ¬(i = I ∧ j = J) →
      ψ i j * ((ph (classPolyG c S T i j) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) = 0) :
    classWG S T (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = ψ I J * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
  have hind : ∀ I' J' : ℤ,
      classWG S T (facN c.w) (indG I' J' : ℤ → ℤ → 𝕜) (m : ℤ) (n : ℤ) c.jets c.rows
        = ((ph (classPolyG c S T I' J') (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    intro I' J'
    rw [classWG_ind, ph_classPolyG hwf]
    rfl
  obtain ⟨L, hLdef⟩ : ∃ L : List (ℤ × ℤ),
      L = (rowClassesG c S T).filter (fun x => decide ¬(x.1 = I ∧ x.2 = J)) := ⟨_, rfl⟩
  have hmemL : ∀ i j : ℤ, (i, j) ∈ rowClassesG c S T → ¬(i = I ∧ j = J) → (i, j) ∈ L := by
    intro i j hij h1
    rw [hLdef, List.mem_filter]
    exact ⟨hij, decide_eq_true h1⟩
  have hnotL : ((I : ℤ), (J : ℤ)) ∉ L := by
    rw [hLdef, List.mem_filter]
    rintro ⟨-, hp⟩
    exact absurd (of_decide_eq_true hp) (by simp)
  obtain ⟨ψ1, hψ1⟩ : ∃ f : ℤ → ℤ → 𝕜, f = fun i j => if (i, j) ∈ L then 0 else ψ i j := ⟨_, rfl⟩
  have hpeel : classWG S T (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = classWG S T (facN c.w) ψ1 (m : ℤ) (n : ℤ) c.jets c.rows := by
    rw [hψ1]
    refine classWG_peelList S T (facN c.w) (m : ℤ) (n : ℤ) c.jets c.rows L ψ ?_
    intro x hx
    rw [hLdef, List.mem_filter] at hx
    obtain ⟨hmem, hp⟩ := hx
    rw [hind]
    exact hsupp x.1 x.2 (by simpa using hmem) (of_decide_eq_true hp)
  have hzero : classWG S T (facN c.w) (fun i j => if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j)
      (m : ℤ) (n : ℤ) c.jets c.rows = 0 := by
    refine classWG_eq_zero S T (facN c.w) _ (m : ℤ) (n : ℤ) c.jets c.rows ?_
    intro i j hij
    show (if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j) = 0
    by_cases h1 : i = I ∧ j = J
    · rw [if_pos h1]
    · rw [if_neg h1, hψ1]
      exact if_pos (hmemL i j hij h1)
  have hval : ψ1 I J = ψ I J := by
    rw [hψ1]
    exact if_neg hnotL
  rw [hpeel, classWG_peel S T (facN c.w) ψ1 (m : ℤ) (n : ℤ) I J c.jets c.rows, hzero, zero_add,
    hval, hind]

/-! ## `J ≠ 0` at a tie slope -/

private lemma zpow_ne_zero'' {a : 𝕜} (ha : a ≠ 0) (e : ℤ) : a ^ e ≠ 0 := zpow_ne_zero _ ha

private lemma ne_zero_of_ordInfT {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

/-- **`J ≠ 0` at a tie slope**, the general-format counterpart of
`JSP773.TriC9.Jval_ne_zero_endsG`.  `hvan` is the **strong** `ends` input — one vanishing class
polynomial per non-main tying class — which is what `JSP773.TriD.ends_soundG` delivers; a merely
vanishing *sum* would not do, because the tying classes carry different weights `λ^{−i} μ^{−j}`. -/
theorem JvalG_ne_zero_ends (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    (f g : RatFunc 𝕜) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) (hP : ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) ≠ 0)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClassesG c S T →
      (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J →
      ¬(i = I ∧ j = J) → ph (classPolyG c S T i j) (m : ℤ) (n : ℤ) = 0) :
    JvalG S T c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInfT hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInfT hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_JvalG_tie c S T I J hS hT hwf hdesc hm hn hlam hmu hfl hgl hslack).ne_zero ?_
  have hmainw : psiTieD I J m n lam mu I J = lam ^ (-I) * mu ^ (-J) := by
    simp [psiTieD]
  have hW : classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
      = lam ^ (-I) * mu ^ (-J) * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    rw [← hmainw]
    refine classWG_eq_mainG hwf I J _ ?_
    intro i j hij hne
    by_cases htie : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J
    · rw [hvan i j hij htie hne]
      simp
    · simp only [psiTieD, if_neg htie, zero_mul]
  rw [hW]
  have hPk : ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (zpow_ne_zero'' hlam (-I)) (zpow_ne_zero'' hmu (-J))) hPk) hfac

/-! ## The two closed-endpoint wrappers -/

/-- **One single closed slope `ρ = xn/xd`** (the 9 `point` identities of the five pairs).  The data
layer supplies only `Bool` replays: `sideOK`, `certWFG`, `certDescOK`, `0 < xd`, `ptSlackOKG`,
`endsOKG`, and the `decide`able `ph (classPolyG c S T I J) xd xn ≠ 0`.  The conclusion holds at
**every** configuration `(m, n)` of that slope; no divisibility of `m` is assumed. -/
theorem JvalG_ne_zero_atPoint (c : Cert) (S T : SideG) (I J xn xd : ℤ) (others : List (ℤ × ℤ))
    (hS : sideOK S = true) (hT : sideOK T = true) (hwf : certWFG c = true)
    (hdesc : certDescOK c = true) (hxd : 0 < xd)
    (hslk : ptSlackOKG c S T I J xn xd = true)
    (hends : endsOKG c S T I J xn xd others = true)
    (hmain : ph (classPolyG c S T I J) xd xn ≠ 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : xd * (n : ℤ) = xn * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr' : (n : ℤ) * xd = (m : ℤ) * xn := by linear_combination hr
  refine JvalG_ne_zero_ends c S T I J hS hT hwf hdesc f g m n hm hn hfinf hginf
    (slackG_of_ptSlackOKG hwf hslk hm hr)
    (ph_ne_zero_of_ratio hm0.ne' hr' hmain) ?_
  intro i j hij htie hne
  exact ph_eq_zero_of_ratio hxd.ne' hr'
    (ends_soundG hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)

/-- **One half-open range `ρ ∈ [ln/ld, hn/hd)`** (the 28 left-closed identities of the five
pairs): the slack and Bernstein replays over the closed range plus one `endsOKG` replay at the
left end.  Inside the range `JSP773.TriD.slack_eqG` makes the `ends` input vacuous; at the left end
it is `ends_soundG`. -/
theorem JvalG_ne_zero_leftClosed (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (others : List (ℤ × ℤ)) (hS : sideOK S = true) (hT : sideOK T = true)
    (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootOKG c S T ln ld hnum hd I J = true)
    (hends : endsOKG c S T I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hint : intervalOK ln ld hnum hd = true := by
    rw [slackOKG, Bool.and_eq_true] at hslk
    exact hslk.1
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  refine JvalG_ne_zero_ends c S T I J hS hT hwf hdesc f g m n hm hn hfinf hginf
    (slackG_of_slackOKG hwf hslk hm hlo hhi.le)
    (classPolyG_ne_zero_of_norootOKG hnr hm0 hlo hhi.le) ?_
  intro i j hij htie hne
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have hr : ld * (n : ℤ) = ln * (m : ℤ) := heq.symm
    have hr' : (n : ℤ) * ld = (m : ℤ) * ln := by linear_combination hr
    exact ph_eq_zero_of_ratio hld.ne' hr'
      (ends_soundG hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)
  · exact absurd (slack_eqG hslk hij hm0 hlt hhi htie) hne

#print axioms leadInf_JvalG_tie
#print axioms classWG_eq_mainG
#print axioms JvalG_ne_zero_ends
#print axioms JvalG_ne_zero_atPoint
#print axioms JvalG_ne_zero_leftClosed

end JSP773.TriD

end
