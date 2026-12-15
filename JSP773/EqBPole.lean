import JSP773.EqBTerm

/-!
# Appendix B §5.2: orders of a single term at the poles, and the easy local bounds

**Leaves of this file** (one small tight group: all are order computations for a *single* term
`termV k f g t`, done with the valuation calculus of `JSP773.RF`).

Plan: plan_B §1.2 ("无穷远", "失配点"), §1.5, §1.6 ("极点型位置" 引理), §2.4 (`pole_term`,
`lone_mark`).  Paper: B §2 (paragraphs 3–5) and B §5.2.

1. `ordInf_termV` — at `∞`, where `ord_∞ f = -m`, `ord_∞ g = -n`:
   `ord_∞ (term) = I m + L n + w`.  Ingredients: `ord_∞ P(f) = -k m`, `ord_∞ f' = -m + 1`
   (`RF.ordInf_deriv`, char 0), so `ord_∞ U = (k-1)m + 1`, `ord_∞ V = (k-1)n + 1`, and
   `ord_∞ Z = (k-1)(m+n) + 3` — the last one is where `m ≠ n` is used
   (`Z ~ (k-1)(m-n) U V / t`, paper B §5.2).
2. `ordAt_termV_pole` — the same computation at a finite pole (`ord_0 f = -m`, `ord_0 g = -n`):
   `ord_0 (term) = I m + L n - w`.  (`ord_0 U = (k-1)m - 1`, `ord_0 Z = (k-1)(m+n) - 3`.)
   The two statements are the `σ = +1` and `σ = -1` instances of plan_B §2.3's `EulerPlace`;
   see the deviation note in `skeleton_B.md` — the abstraction is deliberately skipped, since
   `JSP773.RF` is already a concrete valuation calculus and only two places occur.
3. `ordGE_termV_regular` — at a point where `f`, `g` are regular and `P(f)`, `P(g)` do not vanish,
   every term is regular (`U`, `V`, `Z` are regular there).
4. `ordGE_termV_lone` / `ordGE_termV_lone'` — at an unmatched mark (`P(f)` vanishes, `P(g)` does
   not, or vice versa): `ord ≥ 1 - w`.  Paper B §5.1, last paragraph: one of `U`, `V` is regular,
   the other has a simple pole, `Z` has at most a double pole, and the factor `P(f)P(g)` vanishes
   at least once, so the pole order is at most `max(c,d) + 2e - 1 ≤ w - 1`.
5. `ne_zero_of_unique_min_ordInf` — a finite sum with one strictly `ord_∞`-minimal nonzero summand
   is nonzero, with that order.  Induction on the `Finset` with `RF.ordInf_add_eq_of_lt`.

Hints.
* Everything goes through `RF.ordInf_mul`, `RF.ordInf_pow`, `RF.ordInf_div`, `RF.ordInf_deriv`,
  and their `ordAt` counterparts; the only non-formal step is the leading-coefficient cancellation
  in `Z`, for which the clean route is `Z = U^2 * RF.deriv (V/U)` (plan_B §1.6, a one-line
  `field_simp; ring` from the definitions) plus `ordInf (V/U) = (k-1)(n-m)` and
  `RF.ordInf_deriv` (nonzero because `m ≠ n` and `CharZero`).
* `Pat k f ≠ 0` whenever `f` is not a grid constant; derive it from `ord_∞ f = -m < 0`.
* Estimated 400 lines for 1–4 and 100 for 5; split off 5 if the file grows.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### Private additions to the `RF` calculus

`JSP773.RF` keeps a few trivialities private; we re-derive the ones we need.  -/

private lemma ordAt_one' (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  have h : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
  rw [h, RF.ordAt_C τ one_ne_zero]

private lemma ordAt_zero' (τ : 𝕜) : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
  have h := RF.ordAt_inv τ (0 : RatFunc 𝕜)
  rw [inv_zero] at h
  omega

private lemma ordInf_one' : RF.ordInf (1 : RatFunc 𝕜) = 0 := by
  have h : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
  rw [h, RF.ordInf_ofPoly]
  simp

private lemma ordInf_zero' : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
  have h := RF.ordInf_inv (0 : RatFunc 𝕜)
  rw [inv_zero] at h
  omega

private lemma ordInf_C' (c : 𝕜) : RF.ordInf (RatFunc.C c) = 0 := by
  have h : (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
  rw [h, RF.ordInf_ofPoly]
  simp

/-- The order of a product of nonzero factors. -/
private lemma ordAt_prod {ι : Type*} {τ : 𝕜} {s : Finset ι} {F : ι → RatFunc 𝕜}
    (h : ∀ i ∈ s, F i ≠ 0) : RF.ordAt τ (∏ i ∈ s, F i) = ∑ i ∈ s, RF.ordAt τ (F i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ordAt_one' τ]
  | cons i s hi ih =>
    have hmem : ∀ j ∈ s, F j ≠ 0 := fun j hj => h j (Finset.mem_cons_of_mem hj)
    rw [Finset.prod_cons, Finset.sum_cons,
      RF.ordAt_mul τ (h i (Finset.mem_cons_self i s))
        (Finset.prod_ne_zero_iff.mpr hmem), ih hmem]

/-- Dividing by something of order `0` does not change an `OrdGE` bound. -/
private lemma ordGE_div_of_ordAt_zero {τ : 𝕜} {a : ℤ} {x y : RatFunc 𝕜} (hx : RF.OrdGE τ a x)
    (hy : RF.ordAt τ y = 0) (hy0 : y ≠ 0) : RF.OrdGE τ a (x / y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [RF.ordAt_div τ hx0 hy0, hy, sub_zero]; exact hx.resolve_left hx0)

/-- The Wronskian as a square times a derivative: `Z = U² (V/U)'` (plan_B §1.6).  This is the clean
route to the leading-coefficient cancellation in `Z`. -/
private lemma Zf_eq {k : ℕ} (f g : RatFunc 𝕜) (hU : Uf k f ≠ 0) :
    Zf k f g = Uf k f ^ 2 * RF.deriv (Uf k g / Uf k f) := by
  rw [RF.deriv_div' _ _ hU,
    show Zf k f g = Uf k f * RF.deriv (Uf k g) - RF.deriv (Uf k f) * Uf k g from rfl]
  field_simp

/-! ### Private: the two places as one abstract valuation

The computation of the exact order of a term is literally the same at `∞` and at a finite pole,
with the single parameter `sg = ord (dt) = ±1`; we do it once over the following bundle.  (This is
plan_B §2.3's `EulerPlace`, trimmed to what `JSP773.RF` already provides.) -/

private structure Val (𝕜 : Type*) [Field 𝕜] where
  /-- the valuation -/
  v : RatFunc 𝕜 → ℤ
  /-- the order of `dt` at the place: `-1` at a finite point, `+1` at infinity -/
  sg : ℤ
  v_zero : v 0 = 0
  v_one : v 1 = 0
  v_mul : ∀ {x y : RatFunc 𝕜}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  v_div : ∀ {x y : RatFunc 𝕜}, x ≠ 0 → y ≠ 0 → v (x / y) = v x - v y
  v_pow : ∀ (x : RatFunc 𝕜) (n : ℕ), v (x ^ n) = n * v x
  v_neg : ∀ x : RatFunc 𝕜, v (-x) = v x
  v_C : ∀ {c : 𝕜}, c ≠ 0 → v (RatFunc.C c) = 0
  v_add : ∀ {x y : RatFunc 𝕜}, x ≠ 0 → y ≠ 0 → v x < v y → x + y ≠ 0 ∧ v (x + y) = v x
  v_deriv : ∀ {x : RatFunc 𝕜}, x ≠ 0 → v x ≠ 0 → RF.deriv x ≠ 0 ∧ v (RF.deriv x) = v x + sg

/-- The place at infinity. -/
private def valInf (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : Val 𝕜 where
  v := RF.ordInf
  sg := 1
  v_zero := ordInf_zero'
  v_one := ordInf_one'
  v_mul := fun hx hy => RF.ordInf_mul hx hy
  v_div := fun hx hy => RF.ordInf_div hx hy
  v_pow := fun x n => RF.ordInf_pow x n
  v_neg := fun x => RF.ordInf_neg x
  v_C := fun _ => ordInf_C' _
  v_add := fun hx hy h => RF.ordInf_add_eq_of_lt hx hy h
  v_deriv := fun hx h => RF.ordInf_deriv hx h

/-- The place at a finite point `τ`. -/
private def valAt (τ : 𝕜) : Val 𝕜 where
  v := RF.ordAt τ
  sg := -1
  v_zero := ordAt_zero' τ
  v_one := ordAt_one' τ
  v_mul := fun hx hy => RF.ordAt_mul τ hx hy
  v_div := fun hx hy => RF.ordAt_div τ hx hy
  v_pow := fun x n => RF.ordAt_pow τ x n
  v_neg := fun x => RF.ordAt_neg τ x
  v_C := fun hc => RF.ordAt_C τ hc
  v_add := fun hx hy h => RF.ordAt_add_eq_of_lt τ hx hy h
  v_deriv := fun hx h => ⟨(RF.ordAt_deriv τ hx h).1, by rw [(RF.ordAt_deriv τ hx h).2]; ring⟩

namespace Val

variable (V : Val 𝕜)

private lemma ne_zero_of_v {x : RatFunc 𝕜} (h : V.v x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h V.v_zero

/-- Subtracting a constant from something with a pole changes nothing. -/
private lemma sub_C {x : RatFunc 𝕜} (hx0 : x ≠ 0) (hx : V.v x < 0) (c : 𝕜) :
    x - RatFunc.C c ≠ 0 ∧ V.v (x - RatFunc.C c) = V.v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, sub_zero]
    exact ⟨hx0, rfl⟩
  · have hCne : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
    have hlt : V.v x < V.v (-(RatFunc.C c : RatFunc 𝕜)) := by
      rw [V.v_neg, V.v_C hc]; exact hx
    have h := V.v_add hx0 (neg_ne_zero.2 hCne) hlt
    rw [sub_eq_add_neg]
    exact h

/-- `P(f) = ∏ (f - v_i)` has order `k · ord f` when `f` has a pole. -/
private lemma prod_sub_C {x : RatFunc 𝕜} (hx0 : x ≠ 0) (hx : V.v x < 0) (cs : ℕ → 𝕜) (N : ℕ) :
    (∏ i ∈ range N, (x - RatFunc.C (cs i))) ≠ 0 ∧
      V.v (∏ i ∈ range N, (x - RatFunc.C (cs i))) = (N : ℤ) * V.v x := by
  induction N with
  | zero => simp [V.v_one]
  | succ N ih =>
    obtain ⟨hne, hv⟩ := ih
    obtain ⟨hne2, hv2⟩ := V.sub_C hx0 hx (cs N)
    rw [prod_range_succ]
    refine ⟨mul_ne_zero hne hne2, ?_⟩
    rw [V.v_mul hne hne2, hv, hv2]
    push_cast
    ring

private lemma pat (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {f : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) :
    Pat k f ≠ 0 ∧ V.v (Pat k f) = -((k : ℤ) * (m : ℤ)) := by
  have hlt : V.v f < 0 := by rw [hf]; omega
  have hf0 : f ≠ 0 := V.ne_zero_of_v (by rw [hf]; omega)
  obtain ⟨h1, h2⟩ := V.prod_sub_C hf0 hlt (gv 𝕜 k) k
  refine ⟨h1, ?_⟩
  rw [show Pat k f = ∏ i ∈ range k, (f - RatFunc.C (gv 𝕜 k i)) from rfl, h2, hf]
  ring

private lemma uf {k m : ℕ} (hm : 1 ≤ m) {f : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) :
    Uf k f ≠ 0 ∧ V.v (Uf k f) = ((k : ℤ) - 1) * (m : ℤ) + V.sg := by
  have hf0 : f ≠ 0 := V.ne_zero_of_v (by rw [hf]; omega)
  obtain ⟨hP0, hPv⟩ := V.pat k hm hf
  obtain ⟨hd0, hdv⟩ := V.v_deriv hf0 (by rw [hf]; omega)
  refine ⟨div_ne_zero hd0 hP0, ?_⟩
  rw [show Uf k f = RF.deriv f / Pat k f from rfl, V.v_div hd0 hP0, hdv, hPv, hf]
  ring

private lemma zf {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) (hg : V.v g = -(n : ℤ)) :
    Zf k f g ≠ 0 ∧ V.v (Zf k f g) = ((k : ℤ) - 1) * ((m : ℤ) + (n : ℤ)) + 3 * V.sg := by
  obtain ⟨hU0, hUv⟩ := V.uf (k := k) hm hf
  obtain ⟨hW0, hWv⟩ := V.uf (k := k) hn hg
  have hq0 : Uf k g / Uf k f ≠ 0 := div_ne_zero hW0 hU0
  have hqv : V.v (Uf k g / Uf k f) = ((k : ℤ) - 1) * ((n : ℤ) - (m : ℤ)) := by
    rw [V.v_div hW0 hU0, hUv, hWv]; ring
  have hqne : V.v (Uf k g / Uf k f) ≠ 0 := by
    rw [hqv]
    refine mul_ne_zero ?_ ?_
    · have : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      omega
    · have : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn
      omega
  obtain ⟨hdq0, hdqv⟩ := V.v_deriv hq0 hqne
  have hrep : Zf k f g = Uf k f ^ 2 * RF.deriv (Uf k g / Uf k f) := Zf_eq f g hU0
  refine ⟨by rw [hrep]; exact mul_ne_zero (pow_ne_zero 2 hU0) hdq0, ?_⟩
  rw [hrep, V.v_mul (pow_ne_zero 2 hU0) hdq0, V.v_pow, hUv, hdqv, hqv]
  push_cast
  ring

/-- The exact order of one term at a pole-type place: `I m + L n + sg · w`. -/
private lemma term {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} (hf : V.v f = -(m : ℤ)) (hg : V.v g = -(n : ℤ)) (t : Term) :
    termV k f g t ≠ 0 ∧
      V.v (termV k f g t)
        = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + V.sg * (t.wt : ℤ) := by
  have hf0 : f ≠ 0 := V.ne_zero_of_v (by rw [hf]; omega)
  have hg0 : g ≠ 0 := V.ne_zero_of_v (by rw [hg]; omega)
  obtain ⟨hPf0, hPfv⟩ := V.pat k hm hf
  obtain ⟨hPg0, hPgv⟩ := V.pat k hn hg
  obtain ⟨hU0, hUv⟩ := V.uf (k := k) hm hf
  obtain ⟨hW0, hWv⟩ := V.uf (k := k) hn hg
  obtain ⟨hZ0, hZv⟩ := V.zf hk hm hn hmn hf hg
  have n1 : Pat k f * Pat k g ≠ 0 := mul_ne_zero hPf0 hPg0
  have n2 : Pat k f * Pat k g * f ^ t.a ≠ 0 := mul_ne_zero n1 (pow_ne_zero _ hf0)
  have n3 : Pat k f * Pat k g * f ^ t.a * g ^ t.b ≠ 0 := mul_ne_zero n2 (pow_ne_zero _ hg0)
  have n4 : Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c ≠ 0 :=
    mul_ne_zero n3 (pow_ne_zero _ hU0)
  have n5 : Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d ≠ 0 :=
    mul_ne_zero n4 (pow_ne_zero _ hW0)
  have hterm : termV k f g t
      = Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d * Zf k f g ^ t.e :=
    rfl
  refine ⟨by rw [hterm]; exact mul_ne_zero n5 (pow_ne_zero _ hZ0), ?_⟩
  rw [hterm, V.v_mul n5 (pow_ne_zero _ hZ0), V.v_mul n4 (pow_ne_zero _ hW0),
    V.v_mul n3 (pow_ne_zero _ hU0), V.v_mul n2 (pow_ne_zero _ hg0),
    V.v_mul n1 (pow_ne_zero _ hf0), V.v_mul hPf0 hPg0,
    V.v_pow, V.v_pow, V.v_pow, V.v_pow, V.v_pow,
    hPfv, hPgv, hf, hg, hUv, hWv, hZv]
  simp only [Term.Iv, Term.Lv, Term.wt]
  push_cast
  ring

end Val

/-! ### Private: the local bounds at a point of `𝔸¹` -/

/-- Termwise `OrdGE` bound from bounds on the five factors. -/
private lemma ordGE_termV_core {k : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} {pf pg u w z : ℤ}
    (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hPf : RF.OrdGE τ pf (Pat k f)) (hPg : RF.OrdGE τ pg (Pat k g))
    (hU : RF.OrdGE τ u (Uf k f)) (hW : RF.OrdGE τ w (Uf k g))
    (hZ : RF.OrdGE τ z (Zf k f g)) (t : Term) :
    RF.OrdGE τ (pf + pg + (t.c : ℤ) * u + (t.d : ℤ) * w + (t.e : ℤ) * z) (termV k f g t) := by
  have ha : RF.OrdGE τ 0 (f ^ t.a) := by simpa using hf.pow t.a
  have hb : RF.OrdGE τ 0 (g ^ t.b) := by simpa using hg.pow t.b
  have hc : RF.OrdGE τ ((t.c : ℤ) * u) (Uf k f ^ t.c) := hU.pow t.c
  have hd : RF.OrdGE τ ((t.d : ℤ) * w) (Uf k g ^ t.d) := hW.pow t.d
  have he : RF.OrdGE τ ((t.e : ℤ) * z) (Zf k f g ^ t.e) := hZ.pow t.e
  have hterm : termV k f g t
      = Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d * Zf k f g ^ t.e :=
    rfl
  rw [hterm]
  exact ((((((hPf.mul hPg).mul ha).mul hb).mul hc).mul hd).mul he).mono (le_of_eq (by ring))

/-- At a lone mark of `f` the logarithmic coordinate `U` has a *simple* pole: this is where the
distinctness of the grid levels is used. -/
private lemma ordGE_Uf_lone {k : ℕ} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hPf : 1 ≤ RF.ordAt τ (Pat k f)) (hPf0 : Pat k f ≠ 0) :
    RF.OrdGE τ (-1) (Uf k f) := by
  classical
  have hprod : Pat k f = ∏ i ∈ range k, (f - RatFunc.C (gv 𝕜 k i)) := rfl
  have hfac0 : ∀ i ∈ range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0 := by
    rw [hprod] at hPf0
    exact Finset.prod_ne_zero_iff.mp hPf0
  have hsum : RF.ordAt τ (Pat k f) = ∑ i ∈ range k, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := by
    rw [hprod, ordAt_prod hfac0]
  -- every factor is regular
  have hfacreg : ∀ i ∈ range k, 0 ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := by
    intro i hi
    exact (hf.sub (RF.OrdGE.C τ (gv 𝕜 k i))).resolve_left (hfac0 i hi)
  -- some factor vanishes
  obtain ⟨i₀, hi₀, hi₀pos⟩ :
      ∃ i₀ ∈ range k, 1 ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) := by
    by_contra hcon
    push_neg at hcon
    have hzero : ∀ i ∈ range k, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = 0 := by
      intro i hi
      have := hcon i hi
      have := hfacreg i hi
      omega
    rw [hsum, Finset.sum_congr rfl hzero] at hPf
    simp at hPf
  -- the grid levels are distinct, so no other factor vanishes
  have hgvne : ∀ i j : ℕ, i ≠ j → gv 𝕜 k i ≠ gv 𝕜 k j := by
    intro i j hij h
    rw [gv, gv, sub_left_inj] at h
    have h2 : (2 : 𝕜) ≠ 0 := by norm_num
    exact hij (Nat.cast_injective (mul_left_cancel₀ h2 h))
  have hother : ∀ j ∈ range k, j ≠ i₀ → RF.ordAt τ (f - RatFunc.C (gv 𝕜 k j)) = 0 := by
    intro j hj hne
    have hcne : gv 𝕜 k i₀ - gv 𝕜 k j ≠ 0 :=
      sub_ne_zero.mpr (hgvne i₀ j (Ne.symm hne))
    have hCne : (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜) ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hcne)
    have hC0 : RF.ordAt τ (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜) = 0 :=
      RF.ordAt_C τ hcne
    have hlt : RF.ordAt τ (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜)
        < RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) := by rw [hC0]; omega
    have hadd := RF.ordAt_add_eq_of_lt τ hCne (hfac0 i₀ hi₀) hlt
    have hrw : (RatFunc.C (gv 𝕜 k i₀ - gv 𝕜 k j) : RatFunc 𝕜) + (f - RatFunc.C (gv 𝕜 k i₀))
        = f - RatFunc.C (gv 𝕜 k j) := by
      rw [map_sub]
      ring
    rw [hrw, hC0] at hadd
    exact hadd.2
  have hPeq : RF.ordAt τ (Pat k f) = RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) := by
    rw [hsum, Finset.sum_eq_single_of_mem i₀ hi₀ hother]
  -- the derivative drops the order by exactly one
  have hdne : RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i₀)) ≠ 0 := by omega
  obtain ⟨hd0, hdv⟩ := RF.ordAt_deriv τ (hfac0 i₀ hi₀) hdne
  have hderiv : RF.deriv (f - RatFunc.C (gv 𝕜 k i₀)) = RF.deriv f := by
    rw [RF.deriv_sub, RF.deriv_C, sub_zero]
  rw [hderiv] at hd0 hdv
  refine Or.inr ?_
  rw [show Uf k f = RF.deriv f / Pat k f from rfl, RF.ordAt_div τ hd0 hPf0, hdv, hPeq]
  omega

/-! ### The six leaves -/

/-- **Leaf (medium).** B §5.2 at infinity: the exact order of one term, with the nonvanishing of
its leading coefficient.  `m ≠ n` enters through `Z`. -/
theorem ordInf_termV {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) (t : Term) :
    termV k f g t ≠ 0 ∧
      RF.ordInf (termV k f g t) = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + (t.wt : ℤ) := by
  obtain ⟨h1, h2⟩ := (valInf 𝕜).term hk hm hn hmn hf hg t
  refine ⟨h1, ?_⟩
  have h2' : RF.ordInf (termV k f g t)
      = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + 1 * (t.wt : ℤ) := h2
  rw [h2']
  ring

/-- **Leaf (medium).** B §5.2 at a finite pole of the coordinates (the two-pole case at `τ = 0`):
the exact order of one term. -/
theorem ordAt_termV_pole {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    (t : Term) :
    termV k f g t ≠ 0 ∧
      RF.ordAt τ (termV k f g t) = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) - (t.wt : ℤ) := by
  obtain ⟨h1, h2⟩ := (valAt τ).term hk hm hn hmn hf hg t
  refine ⟨h1, ?_⟩
  have h2' : RF.ordAt τ (termV k f g t)
      = t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ) + (-1) * (t.wt : ℤ) := h2
  rw [h2']
  ring

/-- **Leaf (easy).** At a point that is not a marked point of either coordinate, every term is
regular. -/
theorem ordGE_termV_regular {k : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hPf : RF.ordAt τ (Pat k f) = 0) (hPg : RF.ordAt τ (Pat k g) = 0)
    (hPf0 : Pat k f ≠ 0) (hPg0 : Pat k g ≠ 0) (t : Term) : RF.OrdGE τ 0 (termV k f g t) := by
  have hU : RF.OrdGE τ 0 (Uf k f) :=
    ordGE_div_of_ordAt_zero (RF.OrdGE.deriv_regular hf) hPf hPf0
  have hW : RF.OrdGE τ 0 (Uf k g) :=
    ordGE_div_of_ordAt_zero (RF.OrdGE.deriv_regular hg) hPg hPg0
  have hZ : RF.OrdGE τ 0 (Zf k f g) := by
    have h1 : RF.OrdGE τ (0 + 0) (Uf k f * RF.deriv (Uf k g)) :=
      hU.mul (RF.OrdGE.deriv_regular hW)
    have h2 : RF.OrdGE τ (0 + 0) (RF.deriv (Uf k f) * Uf k g) :=
      (RF.OrdGE.deriv_regular hU).mul hW
    have h3 := h1.sub h2
    exact h3.mono (by norm_num)
  have hPfG : RF.OrdGE τ 0 (Pat k f) := Or.inr (le_of_eq hPf.symm)
  have hPgG : RF.OrdGE τ 0 (Pat k g) := Or.inr (le_of_eq hPg.symm)
  exact (ordGE_termV_core hf hg hPfG hPgG hU hW hZ t).mono (by simp)

/-- **Leaf (medium).** At an unmatched mark of `f` the pole order of a term of weight `w` is at
most `w - 1` (B §5.1, last paragraph). -/
theorem ordGE_termV_lone {k w : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} (hw : 1 ≤ w) (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hPf : 1 ≤ RF.ordAt τ (Pat k f)) (hPg : RF.ordAt τ (Pat k g) = 0)
    (hPf0 : Pat k f ≠ 0) (hPg0 : Pat k g ≠ 0) {t : Term} (hwt : t.wt = w) :
    RF.OrdGE τ (1 - (w : ℤ)) (termV k f g t) := by
  have hU : RF.OrdGE τ (-1) (Uf k f) := ordGE_Uf_lone hf hPf hPf0
  have hW : RF.OrdGE τ 0 (Uf k g) :=
    ordGE_div_of_ordAt_zero (RF.OrdGE.deriv_regular hg) hPg hPg0
  have hZ : RF.OrdGE τ (-2) (Zf k f g) := by
    have h1 : RF.OrdGE τ (-2) (Uf k f * RF.deriv (Uf k g)) :=
      (hU.mul (RF.OrdGE.deriv_regular hW)).mono (by norm_num)
    have h2 : RF.OrdGE τ (-2) (RF.deriv (Uf k f) * Uf k g) :=
      (hU.of_deriv.mul hW).mono (by norm_num)
    exact h1.sub h2
  have hPfG : RF.OrdGE τ 1 (Pat k f) := Or.inr hPf
  have hPgG : RF.OrdGE τ 0 (Pat k g) := Or.inr (le_of_eq hPg.symm)
  refine (ordGE_termV_core hf hg hPfG hPgG hU hW hZ t).mono ?_
  simp only [Term.wt] at hwt
  omega

/-- **Leaf (medium).** The mirror image of `ordGE_termV_lone`: an unmatched mark of `g`. -/
theorem ordGE_termV_lone' {k w : ℕ} {f g : RatFunc 𝕜} {τ : 𝕜} (hw : 1 ≤ w) (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (hPf : RF.ordAt τ (Pat k f) = 0) (hPg : 1 ≤ RF.ordAt τ (Pat k g))
    (hPf0 : Pat k f ≠ 0) (hPg0 : Pat k g ≠ 0) {t : Term} (hwt : t.wt = w) :
    RF.OrdGE τ (1 - (w : ℤ)) (termV k f g t) := by
  have hU : RF.OrdGE τ 0 (Uf k f) :=
    ordGE_div_of_ordAt_zero (RF.OrdGE.deriv_regular hf) hPf hPf0
  have hW : RF.OrdGE τ (-1) (Uf k g) := ordGE_Uf_lone hg hPg hPg0
  have hZ : RF.OrdGE τ (-2) (Zf k f g) := by
    have h1 : RF.OrdGE τ (-2) (Uf k f * RF.deriv (Uf k g)) :=
      (hU.mul hW.of_deriv).mono (by norm_num)
    have h2 : RF.OrdGE τ (-2) (RF.deriv (Uf k f) * Uf k g) :=
      (hU.of_deriv.mul hW).mono (by norm_num)
    exact h1.sub h2
  have hPfG : RF.OrdGE τ 0 (Pat k f) := Or.inr (le_of_eq hPf.symm)
  have hPgG : RF.OrdGE τ 1 (Pat k g) := Or.inr hPg
  refine (ordGE_termV_core hf hg hPfG hPgG hU hW hZ t).mono ?_
  simp only [Term.wt] at hwt
  omega

/-- **Leaf (easy).** A finite sum with a unique summand of strictly least order at infinity is
nonzero, and its order is that of the least summand.  This is the source of the contradiction in
B §2 and B §5.2. -/
theorem ne_zero_of_unique_min_ordInf {ι : Type*} {s : Finset ι} (F : ι → RatFunc 𝕜) {x₀ : ι}
    (hx₀ : x₀ ∈ s) (h₀ : F x₀ ≠ 0)
    (hlt : ∀ x ∈ s, x ≠ x₀ → F x = 0 ∨ RF.ordInf (F x₀) < RF.ordInf (F x)) :
    (∑ x ∈ s, F x) ≠ 0 ∧ RF.ordInf (∑ x ∈ s, F x) = RF.ordInf (F x₀) := by
  classical
  have hsplit : ∑ x ∈ s, F x = F x₀ + ∑ x ∈ s.erase x₀, F x :=
    (Finset.add_sum_erase s F hx₀).symm
  have hrest : RF.InfGE (RF.ordInf (F x₀) + 1) (∑ x ∈ s.erase x₀, F x) := by
    refine RF.InfGE.sum ?_
    intro x hx
    rcases hlt x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  rcases eq_or_ne (∑ x ∈ s.erase x₀, F x) 0 with hz | hz
  · rw [hsplit, hz, add_zero]
    exact ⟨h₀, rfl⟩
  · have hge := hrest.resolve_left hz
    have hlt2 : RF.ordInf (F x₀) < RF.ordInf (∑ x ∈ s.erase x₀, F x) := by omega
    obtain ⟨hne, heq⟩ := RF.ordInf_add_eq_of_lt h₀ hz hlt2
    rw [hsplit]
    exact ⟨hne, heq⟩

end JSP773.EqB
