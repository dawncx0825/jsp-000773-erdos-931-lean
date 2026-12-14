import JSP773.TriC6Lead

/-!
# Appendix C (k = ℓ = 3): grouping the certificate rows by class (plan_C §1.6, fourth bullet)

At a **closed endpoint** of a certificate's slope range several `(I, J′)` classes tie for the
leading degree at infinity, so `JSP773.TriC6.RowsOK` — "every row is in the main class `(−1, 1)` or
of strictly smaller degree" — is *false* there (at `(m, n) = (4, 5)` the class `(−11, 9)` of
`JSP773.TriC3.endsOK_middle_lo` has `4·(−11) + 5·9 = 1 = n − m`).  What `JSP773.TriC3.ends_sound`
gives instead is that *each tying class other than the main one sums to zero*, i.e. a statement
about a whole class of rows, not about one row.

This file is the bookkeeping that turns such per-class facts into a statement about the row sum of
the certificate.  `classW c fw ψ M N` is the row sum weighted by an arbitrary function `ψ` of the
row's class:

  `classW c fw ψ M N = Σ_{rows r} ψ(I_r, J′_r) · Σ_{(c,d,z) ∈ B_{k(r)}} C_r z (w!/∏(ν−1)!) N^{Σd} M^{Σc}`

(the inner sum is `JSP773.TriC3.monoSpec`, so `classW` with `ψ` the indicator of `(I, J)` is
`JSP773.TriC3.classSpec c fw I J M N`, hence `ph (classPoly c I J) M N` by `ph_classPoly`).  It is
linear in `ψ`, which is all that is needed:

* `classW_ind` — the indicator of a class evaluates to that class's `classSpec`;
* `classW_peel` — split off one class: `classW ψ = classW (ψ with (I,J) ↦ 0) + ψ(I,J)·classW 1_{(I,J)}`;
* `classW_peelList` — peel a whole list of classes whose contribution vanishes;
* `classW_eq_zero` — a weight supported off the certificate's row classes contributes nothing.

`JSP773/TriC8Lead.lean` identifies the leading coefficient of `J` at infinity with `classW` at the
weight `ψ(i, j) = λ^{−i} μ^{−j}` restricted to the tying classes, and `JSP773/TriC8Ends.lean` runs
the peeling to get `J ≠ 0` at the two closed endpoints of `triple-middle`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC8

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## The class-weighted row sum -/

/-- The indicator of the class `(I, J)`. -/
def ind (I J : ℤ) : ℤ → ℤ → 𝕜 := fun i j => if i = I ∧ j = J then 1 else 0

/-- The rows of one group, each weighted by `ψ` of its class; the integer factor is the one
`JSP773.TriC3.rowsSpec` attaches to the row. -/
def rowsW (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      ψ (Iv c jt.u r.a) (Jv c jt.v r.b)
          * ((monoSpec fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ)) M N jt.ms : ℤ)
              : 𝕜)
        + rowsW c fw ψ M N jt rs

/-- All rows of the certificate, each weighted by `ψ` of its class.  Mirrors
`JSP773.TriC3.classSpec`. -/
def classW (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsW c fw ψ M N jt rs + classW c fw ψ M N js rss

/-- The `Prop`-valued class test used by `rowsW` and the `Bool` one used by
`JSP773.TriC3.rowsSpec` agree. -/
lemma guard_iff (c : Cert) (jt : Jet) (r : Row) (I J : ℤ) :
    (Iv c jt.u r.a = I ∧ Jv c jt.v r.b = J)
      ↔ (rowI c jt.u r.a == I && rowJ c jt.v r.b == J) = true := by
  rw [Iv_eq_rowI, Jv_eq_rowJ]
  simp

/-! ## The indicator weight -/

lemma rowsW_ind (c : Cert) (fw : ℕ) (I J M N : ℤ) (jt : Jet) : ∀ rs : List Row,
    rowsW c fw (ind I J : ℤ → ℤ → 𝕜) M N jt rs = ((rowsSpec c fw I J M N jt rs : ℤ) : 𝕜)
  | [] => by rw [rowsW, rowsSpec]; simp
  | r :: rs => by
    rw [rowsW, rowsSpec, rowsW_ind c fw I J M N jt rs]
    simp only [ind]
    by_cases hc : Iv c jt.u r.a = I ∧ Jv c jt.v r.b = J
    · rw [if_pos hc, if_pos ((guard_iff c jt r I J).mp hc)]
      push_cast
      ring
    · rw [if_neg hc, if_neg (fun h => hc ((guard_iff c jt r I J).mpr h))]
      push_cast
      ring

/-- **The indicator of a class evaluates to that class's sum.**  Together with
`JSP773.TriC3.ph_classPoly` this says `classW c (facN w) 1_{(I,J)} m n = ph (classPoly c I J) m n`
in `𝕜`. -/
lemma classW_ind (c : Cert) (fw : ℕ) (I J M N : ℤ) : ∀ (js : List Jet) (rss : List (List Row)),
    classW c fw (ind I J : ℤ → ℤ → 𝕜) M N js rss = ((classSpec c fw I J M N js rss : ℤ) : 𝕜)
  | [], rss => by
      rw [classW, show classSpec c fw I J M N ([] : List Jet) rss = 0 from rfl]
      simp
  | jt :: js, [] => by
      rw [classW, show classSpec c fw I J M N (jt :: js) ([] : List (List Row)) = 0 from rfl]
      simp
  | jt :: js, rs :: rss => by
    rw [classW, classSpec, rowsW_ind, classW_ind c fw I J M N js rss]
    push_cast
    ring

/-! ## Peeling one class off the weight -/

lemma rowsW_peel (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) (jt : Jet) :
    ∀ rs : List Row,
      rowsW c fw ψ M N jt rs
        = rowsW c fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N jt rs
          + ψ I J * rowsW c fw (ind I J : ℤ → ℤ → 𝕜) M N jt rs
  | [] => by rw [rowsW, rowsW, rowsW]; ring
  | r :: rs => by
    rw [rowsW, rowsW, rowsW, rowsW_peel c fw ψ M N I J jt rs]
    simp only [ind]
    by_cases hc : Iv c jt.u r.a = I ∧ Jv c jt.v r.b = J
    · simp only [if_pos hc]
      rw [hc.1, hc.2]
      ring
    · simp only [if_neg hc]
      ring

/-- **Peeling.**  The contribution of the class `(I, J)` splits off linearly. -/
lemma classW_peel (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      classW c fw ψ M N js rss
        = classW c fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N js rss
          + ψ I J * classW c fw (ind I J : ℤ → ℤ → 𝕜) M N js rss
  | [], rss => by rw [classW, classW, classW]; ring
  | jt :: js, [] => by rw [classW, classW, classW]; ring
  | jt :: js, rs :: rss => by
    rw [classW, classW, classW, classW_peel c fw ψ M N I J js rss,
      rowsW_peel c fw ψ M N I J jt rs]
    ring

/-! ## A weight supported off the row classes contributes nothing -/

lemma rowsW_eq_zero (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) :
    ∀ rs : List Row, (∀ r ∈ rs, ψ (Iv c jt.u r.a) (Jv c jt.v r.b) = 0) →
      rowsW c fw ψ M N jt rs = 0
  | [], _ => by rw [rowsW]
  | r :: rs, h => by
    rw [rowsW, h r (by simp), rowsW_eq_zero c fw ψ M N jt rs (fun x hx => h x (by simp [hx]))]
    ring

/-- A weight vanishing on every class carried by a row of the certificate contributes nothing. -/
lemma classW_eq_zero (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ i j : ℤ, (i, j) ∈ classesGo c js rss → ψ i j = 0) → classW c fw ψ M N js rss = 0
  | [], rss, _ => by rw [classW]
  | jt :: js, [], _ => by rw [classW]
  | jt :: js, rs :: rss, h => by
    have h1 : ∀ r ∈ rs, ψ (Iv c jt.u r.a) (Jv c jt.v r.b) = 0 := by
      intro r hr
      refine h _ _ ?_
      rw [classesGo, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨r, hr, rfl⟩)
    have h2 : ∀ i j : ℤ, (i, j) ∈ classesGo c js rss → ψ i j = 0 := by
      intro i j hij
      refine h i j ?_
      rw [classesGo, List.mem_append]
      exact Or.inr hij
    rw [classW, rowsW_eq_zero c fw ψ M N jt rs h1, classW_eq_zero c fw ψ M N js rss h2, add_zero]

/-! ## Peeling a list of classes -/

/-- **Peeling a list of classes whose contribution vanishes.**  No `Nodup` is required: peeling a
class twice is harmless, because after the first peel its weight is `0`. -/
lemma classW_peelList (c : Cert) (fw : ℕ) (M N : ℤ) (js : List Jet) (rss : List (List Row)) :
    ∀ (L : List (ℤ × ℤ)) (ψ : ℤ → ℤ → 𝕜),
      (∀ x ∈ L, ψ x.1 x.2 * classW c fw (ind x.1 x.2 : ℤ → ℤ → 𝕜) M N js rss = 0) →
      classW c fw ψ M N js rss
        = classW c fw (fun i j => if (i, j) ∈ L then 0 else ψ i j) M N js rss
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
    have hrec := classW_peelList c fw M N js rss L
      (fun i j => if i = x.1 ∧ j = x.2 then (0 : 𝕜) else ψ i j) (by
        intro y hy
        by_cases h2 : y.1 = x.1 ∧ y.2 = x.2
        · simp only [if_pos h2, zero_mul]
        · simpa only [if_neg h2] using h y (by simp [hy]))
    rw [classW_peel c fw ψ M N x.1 x.2 js rss, h x (by simp), add_zero, hrec, hfun]

end JSP773.TriC8

end
