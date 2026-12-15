import JSP773.EqBAM2CoreMark

/-!
# Appendix A milestone M3, upstream half: the rational averaging core (Venkat §4.8)

This file is the **pure `ℚ` part** of Venkat §4.8 (plan_A §3.6, §8.4(iii)): the two-step averaging
operator on the marked grids, its eigenvalue bound, the existence of a fixed monic quadratic, and
the maximum principle.  No polynomials and no field `𝕜` occur here; everything is a finite sum of
rationals.  `JSP773/EqBAM3Fib.lean` builds an `Avg` out of the two-pole pencil and feeds the
moment hypotheses in from `JSP773.EqB.LTr`.

## The data

`Avg ι` packages one marked point set `E` with

* an `f`-level `a t ∈ [1, k]` and a `g`-level `b t ∈ [1, ℓ]`;
* positive local degrees `p t` (for `f`) and `q t` (for `g`);
* *exact* fibre weights: every `f`-level has `∑ p = M`, every `g`-level has `∑ q = M`
  (`M = 2m` for the two-pole pencil).

`Avg.S` averages a function of the `g`-level over an `f`-fibre, `Avg.T` the other way, and
`Avg.MM = S ∘ T` is Venkat's `M = ST`.  Both are unital (`S_const`), monotone (`S_mono`) and
sup-norm contracting (`MM_abs_le`) — that is all "stochastic" means here.

## The argument (plan_A §8.4(iii), which replaces Venkat's Cesàro limit)

Venkat takes a convergent subsequence of the Cesàro averages of `Mʲ X²`.  plan_A §8.4(iii) replaces
this by three-dimensional linear algebra, and the version below needs **no iteration at all**:

* `abs_mu_le` — if `MM v = μ·v` on the grid and `v ≢ 0`, then `|μ| ≤ 1`: evaluate at a point where
  `|v|` is maximal.  (This is "a stochastic matrix has spectral radius ≤ 1", for one eigenvector.)
* `shift_zero` — if `MM v = v + c` on the grid then `c = 0`: the maximum gives `c ≤ 0`, the minimum
  `c ≥ 0`.  (This is the rank-one Jordan block of plan_A's `no_jordan_at_one`, without matrices.)
* `main` — with the moments of `S` and `T` as hypotheses, `MM` is triangular on `⟨1, n, n²⟩` with
  diagonal `(1, α, λ)`, `α = a₁a₂`, `λ = l₁l₂`.  Eigenvectors built by solving one linear equation
  give `α ≤ 1` and then `λ ≤ 1`; when `λ = 1`, `shift_zero` produces a *monic* fixed quadratic
  `n² + g·n` (for `α = 1` one first gets `β = 0`, then `γ = δ = 0` from the two endpoint
  comparisons `2k·n - k² ≤ n² ≤ k²` and `1 ≤ n² ≤ (k+1)n - k`).
* `avg_eq` — the maximum principle, in the form plan_A §8.4(iii) drafts it, and **without
  induction on `|E|`**: among the points where `u(a t) ≠ w(b t)` take one maximising
  `max (u (a t)) (w (b t))`; the averaging identity over its own fibre produces another bad point
  with a strictly larger maximum.  (The point found lies in the *same* fibre, so its `u`-value —
  or `w`-value — is unchanged, which is what makes it bad.)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB.M3A

open Finset

variable {ι : Type*}

/-- The level itself, as a function on the grid. -/
def lev1 : ℕ → ℚ := fun n => (n : ℚ)

/-- The square of the level. -/
def lev2 : ℕ → ℚ := fun n => (n : ℚ) ^ 2

@[simp] lemma lev1_apply (n : ℕ) : lev1 n = (n : ℚ) := rfl

@[simp] lemma lev2_apply (n : ℕ) : lev2 n = (n : ℚ) ^ 2 := rfl

/-! ### The data -/

/-- **Venkat §4.8's averaging data.**  A marked set with two levels, two positive local degrees and
exact fibre weights `M` on both sides. -/
structure Avg (ι : Type*) where
  /-- The marked points. -/
  E : Finset ι
  /-- The `f`-level, in `[1, k]`. -/
  a : ι → ℕ
  /-- The `g`-level, in `[1, ℓ]`. -/
  b : ι → ℕ
  /-- The local degree of `f`. -/
  p : ι → ℚ
  /-- The local degree of `g`. -/
  q : ι → ℚ
  /-- The number of `f`-levels. -/
  k : ℕ
  /-- The number of `g`-levels. -/
  l : ℕ
  /-- The common fibre weight (`2m` for the two-pole pencil). -/
  M : ℚ
  hk : 3 ≤ k
  hl : 3 ≤ l
  hM : 0 < M
  hp : ∀ t ∈ E, 0 < p t
  hq : ∀ t ∈ E, 0 < q t
  ha : ∀ t ∈ E, 1 ≤ a t ∧ a t ≤ k
  hb : ∀ t ∈ E, 1 ≤ b t ∧ b t ≤ l
  hfa : ∀ i, 1 ≤ i → i ≤ k → ∑ t ∈ E.filter (fun t => a t = i), p t = M
  hfb : ∀ j, 1 ≤ j → j ≤ l → ∑ t ∈ E.filter (fun t => b t = j), q t = M

namespace Avg

variable (A : Avg ι)

/-- The average of a function of the `g`-level over the `f`-fibre at level `i`. -/
def S (w : ℕ → ℚ) (i : ℕ) : ℚ :=
  (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t * w (A.b t)) / A.M

/-- The average of a function of the `f`-level over the `g`-fibre at level `j`. -/
def T (v : ℕ → ℚ) (j : ℕ) : ℚ :=
  (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t * v (A.a t)) / A.M

/-- Venkat's two-step operator `M = S T`. -/
def MM (v : ℕ → ℚ) : ℕ → ℚ := A.S (A.T v)

/-! ### Linearity -/

/-- `S` only looks at the `g`-grid. -/
lemma S_congr {w w' : ℕ → ℚ} (h : ∀ j, 1 ≤ j → j ≤ A.l → w j = w' j) (i : ℕ) :
    A.S w i = A.S w' i := by
  refine congrArg (· / A.M) (Finset.sum_congr rfl fun t ht => ?_)
  have htE := (Finset.mem_filter.mp ht).1
  rw [h _ (A.hb t htE).1 (A.hb t htE).2]

/-- `T` only looks at the `f`-grid. -/
lemma T_congr {v v' : ℕ → ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → v i = v' i) (j : ℕ) :
    A.T v j = A.T v' j := by
  refine congrArg (· / A.M) (Finset.sum_congr rfl fun t ht => ?_)
  have htE := (Finset.mem_filter.mp ht).1
  rw [h _ (A.ha t htE).1 (A.ha t htE).2]

private lemma S_aff (w₂ w₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) :
    A.S (fun j => c₂ * w₂ j + c₁ * w₁ j + c₀) i = c₂ * A.S w₂ i + c₁ * A.S w₁ i + c₀ := by
  have hsum : ∑ t ∈ A.E.filter (fun t => A.a t = i),
        A.p t * (c₂ * w₂ (A.b t) + c₁ * w₁ (A.b t) + c₀)
      = c₂ * (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t * w₂ (A.b t))
        + c₁ * (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t * w₁ (A.b t))
        + c₀ * (∑ t ∈ A.E.filter (fun t => A.a t = i), A.p t) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hMne : A.M ≠ 0 := A.hM.ne'
  rw [S, S, S, hsum, A.hfa i hi1 hik]
  field_simp

private lemma T_aff (v₂ v₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ) {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ A.l) :
    A.T (fun n => c₂ * v₂ n + c₁ * v₁ n + c₀) j = c₂ * A.T v₂ j + c₁ * A.T v₁ j + c₀ := by
  have hsum : ∑ t ∈ A.E.filter (fun t => A.b t = j),
        A.q t * (c₂ * v₂ (A.a t) + c₁ * v₁ (A.a t) + c₀)
      = c₂ * (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t * v₂ (A.a t))
        + c₁ * (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t * v₁ (A.a t))
        + c₀ * (∑ t ∈ A.E.filter (fun t => A.b t = j), A.q t) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hMne : A.M ≠ 0 := A.hM.ne'
  rw [T, T, T, hsum, A.hfb j hj1 hjl]
  field_simp

/-- Linearity of `S`, in the shape that avoids all beta-reduction trouble: the input is an opaque
`w` together with an identity holding on the `g`-grid. -/
lemma S_affine (w w₂ w₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ)
    (hw : ∀ j, 1 ≤ j → j ≤ A.l → w j = c₂ * w₂ j + c₁ * w₁ j + c₀)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) :
    A.S w i = c₂ * A.S w₂ i + c₁ * A.S w₁ i + c₀ := by
  rw [A.S_congr (w' := fun j => c₂ * w₂ j + c₁ * w₁ j + c₀) hw i]
  exact A.S_aff w₂ w₁ c₂ c₁ c₀ hi1 hik

/-- Linearity of `T`. -/
lemma T_affine (v v₂ v₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ)
    (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c₂ * v₂ n + c₁ * v₁ n + c₀)
    {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ A.l) :
    A.T v j = c₂ * A.T v₂ j + c₁ * A.T v₁ j + c₀ := by
  rw [A.T_congr (v' := fun n => c₂ * v₂ n + c₁ * v₁ n + c₀) hv j]
  exact A.T_aff v₂ v₁ c₂ c₁ c₀ hj1 hjl

lemma S_const (w : ℕ → ℚ) (c : ℚ) (hw : ∀ j, 1 ≤ j → j ≤ A.l → w j = c)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) : A.S w i = c := by
  have h := A.S_affine w w w 0 0 c (fun j hj1 hjl => by rw [hw j hj1 hjl]; ring) hi1 hik
  simpa using h

lemma T_const (v : ℕ → ℚ) (c : ℚ) (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c)
    {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ A.l) : A.T v j = c := by
  have h := A.T_affine v v v 0 0 c (fun n hn1 hnk => by rw [hv n hn1 hnk]; ring) hj1 hjl
  simpa using h

lemma MM_affine (v v₂ v₁ : ℕ → ℚ) (c₂ c₁ c₀ : ℚ)
    (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c₂ * v₂ n + c₁ * v₁ n + c₀)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) :
    A.MM v i = c₂ * A.MM v₂ i + c₁ * A.MM v₁ i + c₀ := by
  rw [MM, MM, MM]
  exact A.S_affine (A.T v) (A.T v₂) (A.T v₁) c₂ c₁ c₀
    (fun j hj1 hjl => A.T_affine v v₂ v₁ c₂ c₁ c₀ hv hj1 hjl) hi1 hik

lemma MM_const (v : ℕ → ℚ) (c : ℚ) (hv : ∀ n, 1 ≤ n → n ≤ A.k → v n = c)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ A.k) : A.MM v i = c := by
  have h := A.MM_affine v v v 0 0 c (fun n hn1 hnk => by rw [hv n hn1 hnk]; ring) hi1 hik
  simpa using h

/-! ### Monotonicity and the sup-norm bound -/

lemma S_mono {w w' : ℕ → ℚ} (h : ∀ j, 1 ≤ j → j ≤ A.l → w j ≤ w' j) (i : ℕ) :
    A.S w i ≤ A.S w' i := by
  rw [S, S, div_le_div_iff_of_pos_right A.hM]
  refine Finset.sum_le_sum fun t ht => ?_
  have htE := (Finset.mem_filter.mp ht).1
  exact mul_le_mul_of_nonneg_left (h _ (A.hb t htE).1 (A.hb t htE).2) (A.hp t htE).le

lemma T_mono {v v' : ℕ → ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → v i ≤ v' i) (j : ℕ) :
    A.T v j ≤ A.T v' j := by
  rw [T, T, div_le_div_iff_of_pos_right A.hM]
  refine Finset.sum_le_sum fun t ht => ?_
  have htE := (Finset.mem_filter.mp ht).1
  exact mul_le_mul_of_nonneg_left (h _ (A.ha t htE).1 (A.ha t htE).2) (A.hq t htE).le

lemma MM_mono {v v' : ℕ → ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → v i ≤ v' i) (i : ℕ) :
    A.MM v i ≤ A.MM v' i :=
  A.S_mono (fun j _ _ => A.T_mono h j) i

lemma MM_abs_le {v : ℕ → ℚ} {C : ℚ} (h : ∀ i, 1 ≤ i → i ≤ A.k → |v i| ≤ C) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ A.k) : |A.MM v i| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : A.MM (fun _ => -C) i ≤ A.MM v i :=
      A.MM_mono (fun n hn1 hnk => neg_le_of_abs_le (h n hn1 hnk)) i
    rwa [A.MM_const (fun _ => -C) (-C) (fun _ _ _ => rfl) hi1 hik] at h1
  · have h1 : A.MM v i ≤ A.MM (fun _ => C) i :=
      A.MM_mono (fun n hn1 hnk => le_of_abs_le (h n hn1 hnk)) i
    rwa [A.MM_const (fun _ => C) C (fun _ _ _ => rfl) hi1 hik] at h1

/-! ### The two spectral facts -/

private lemma grid_nonempty : (Finset.Icc 1 A.k).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by have := A.hk; omega⟩⟩

/-- **A stochastic average has spectral radius at most one.**  If `MM v = μ·v` on the grid and `v`
does not vanish identically there, then `|μ| ≤ 1`. -/
theorem abs_mu_le {v : ℕ → ℚ} {μ : ℚ}
    (hv : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = μ * v i)
    (hne : ∃ i, 1 ≤ i ∧ i ≤ A.k ∧ v i ≠ 0) : |μ| ≤ 1 := by
  obtain ⟨i₀, hi₀, hmax⟩ :=
    Finset.exists_max_image (Finset.Icc 1 A.k) (fun i => |v i|) A.grid_nonempty
  obtain ⟨hi₀1, hi₀k⟩ := Finset.mem_Icc.mp hi₀
  have hbnd : ∀ i, 1 ≤ i → i ≤ A.k → |v i| ≤ |v i₀| := fun i h1 h2 =>
    hmax i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hpos : 0 < |v i₀| := by
    obtain ⟨i, h1, h2, hvi⟩ := hne
    exact lt_of_lt_of_le (abs_pos.mpr hvi) (hbnd i h1 h2)
  have hkey : |μ| * |v i₀| ≤ 1 * |v i₀| := by
    have h1 : |A.MM v i₀| ≤ |v i₀| := A.MM_abs_le hbnd hi₀1 hi₀k
    rw [hv i₀ hi₀1 hi₀k, abs_mul] at h1
    linarith
  exact le_of_mul_le_mul_right hkey hpos

/-- **No rank-one Jordan block at the eigenvalue one.**  If `MM v = v + c` on the grid then `c = 0`
(plan_A §8.4(iii)'s replacement for `no_jordan_at_one`, proved from the maximum and the minimum). -/
theorem shift_zero {v : ℕ → ℚ} {c : ℚ}
    (hv : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = v i + c) : c = 0 := by
  have hle : c ≤ 0 := by
    obtain ⟨i₀, hi₀, hmax⟩ :=
      Finset.exists_max_image (Finset.Icc 1 A.k) (fun i => v i) A.grid_nonempty
    obtain ⟨hi₀1, hi₀k⟩ := Finset.mem_Icc.mp hi₀
    have h1 : A.MM v i₀ ≤ A.MM (fun _ => v i₀) i₀ :=
      A.MM_mono (fun i h1 h2 => hmax i (Finset.mem_Icc.mpr ⟨h1, h2⟩)) i₀
    rw [hv i₀ hi₀1 hi₀k,
      A.MM_const (fun _ => v i₀) (v i₀) (fun _ _ _ => rfl) hi₀1 hi₀k] at h1
    linarith
  have hge : 0 ≤ c := by
    obtain ⟨i₀, hi₀, hmin⟩ :=
      Finset.exists_max_image (Finset.Icc 1 A.k) (fun i => -v i) A.grid_nonempty
    obtain ⟨hi₀1, hi₀k⟩ := Finset.mem_Icc.mp hi₀
    have h1 : A.MM (fun _ => v i₀) i₀ ≤ A.MM v i₀ := by
      refine A.MM_mono (fun i h1 h2 => ?_) i₀
      have h2' : -v i ≤ -v i₀ := hmin i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      linarith
    rw [hv i₀ hi₀1 hi₀k,
      A.MM_const (fun _ => v i₀) (v i₀) (fun _ _ _ => rfl) hi₀1 hi₀k] at h1
    linarith
  linarith

/-! ### The maximum principle -/

/-- One averaging step: if the weighted average of `val` over a fibre is `V` and some point of the
fibre has `val < V`, then another point of the same fibre has `val > V`. -/
private lemma fibre_step {E : Finset ι} {idx : ι → ℕ} {wt val : ι → ℚ} {Mw V : ℚ} {i : ℕ}
    (hM : 0 < Mw) (hwt : ∀ t ∈ E, 0 < wt t)
    (hsum : ∑ t ∈ E.filter (fun t => idx t = i), wt t = Mw)
    (hV : V = (∑ t ∈ E.filter (fun t => idx t = i), wt t * val t) / Mw)
    {t₀ : ι} (ht₀ : t₀ ∈ E) (hidx : idx t₀ = i) (hlt : val t₀ < V) :
    ∃ s ∈ E, idx s = i ∧ V < val s := by
  by_contra hcon
  push_neg at hcon
  have hmem : t₀ ∈ E.filter (fun t => idx t = i) := Finset.mem_filter.mpr ⟨ht₀, hidx⟩
  have hkey : ∑ t ∈ E.filter (fun t => idx t = i), wt t * val t
      < ∑ t ∈ E.filter (fun t => idx t = i), wt t * V := by
    refine Finset.sum_lt_sum (fun t ht => ?_) ⟨t₀, hmem, ?_⟩
    · have htE := (Finset.mem_filter.mp ht).1
      have hidx' := (Finset.mem_filter.mp ht).2
      exact mul_le_mul_of_nonneg_left (hcon t htE hidx') (hwt t htE).le
    · exact mul_lt_mul_of_pos_left hlt (hwt t₀ ht₀)
  rw [← Finset.sum_mul, hsum] at hkey
  have hVM : V * Mw = ∑ t ∈ E.filter (fun t => idx t = i), wt t * val t := by
    rw [hV, div_mul_cancel₀ _ hM.ne']
  nlinarith [hkey, hVM]

/-- **The maximum principle (plan_A §8.4(iii)'s `avg_eq`).**  If `u` is the `S`-average of `w` on
the `f`-grid and `w` is the `T`-average of `u` on the `g`-grid, then `u` and `w` agree at every
marked point.  No induction on `|E|`: a maximal counterexample produces a larger one. -/
theorem avg_eq {u w : ℕ → ℚ}
    (hu : ∀ i, 1 ≤ i → i ≤ A.k → u i = A.S w i)
    (hw : ∀ j, 1 ≤ j → j ≤ A.l → w j = A.T u j) :
    ∀ t ∈ A.E, u (A.a t) = w (A.b t) := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₁, ht₁E, ht₁⟩ := hcon
  set B := A.E.filter (fun t => u (A.a t) ≠ w (A.b t)) with hBdef
  have hBne : B.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁E, ht₁⟩⟩
  obtain ⟨t₀, ht₀B, ht₀max⟩ :=
    Finset.exists_max_image B (fun t => max (u (A.a t)) (w (A.b t))) hBne
  have ht₀E : t₀ ∈ A.E := (Finset.mem_filter.mp ht₀B).1
  have ht₀ne : u (A.a t₀) ≠ w (A.b t₀) := (Finset.mem_filter.mp ht₀B).2
  rcases lt_or_gt_of_ne ht₀ne with hlt | hgt
  · -- `w (b t₀) > u (a t₀)`: average `u` over the `g`-fibre of `b t₀`
    obtain ⟨hj1, hjl⟩ := A.hb t₀ ht₀E
    have hV : w (A.b t₀)
        = (∑ t ∈ A.E.filter (fun t => A.b t = A.b t₀), A.q t * u (A.a t)) / A.M := by
      rw [hw _ hj1 hjl]; rfl
    obtain ⟨s, hsE, hsb, hsgt⟩ :=
      fibre_step A.hM A.hq (A.hfb _ hj1 hjl) hV ht₀E rfl hlt
    have hsB : s ∈ B := by
      refine Finset.mem_filter.mpr ⟨hsE, ?_⟩
      rw [hsb]
      exact fun h => absurd h (ne_of_gt hsgt)
    have hmax := ht₀max s hsB
    simp only [hsb] at hmax hsgt
    have h1 : max (u (A.a t₀)) (w (A.b t₀)) = w (A.b t₀) := max_eq_right hlt.le
    have h2 : u (A.a s) ≤ max (u (A.a s)) (w (A.b t₀)) := le_max_left _ _
    rw [h1] at hmax
    linarith
  · -- `u (a t₀) > w (b t₀)`: average `w` over the `f`-fibre of `a t₀`
    obtain ⟨hi1, hik⟩ := A.ha t₀ ht₀E
    have hV : u (A.a t₀)
        = (∑ t ∈ A.E.filter (fun t => A.a t = A.a t₀), A.p t * w (A.b t)) / A.M := by
      rw [hu _ hi1 hik]; rfl
    obtain ⟨s, hsE, hsa, hsgt⟩ :=
      fibre_step A.hM A.hp (A.hfa _ hi1 hik) hV ht₀E rfl hgt
    have hsB : s ∈ B := by
      refine Finset.mem_filter.mpr ⟨hsE, ?_⟩
      rw [hsa]
      exact fun h => absurd h.symm (ne_of_gt hsgt)
    have hmax := ht₀max s hsB
    simp only [hsa] at hmax hsgt
    have h1 : max (u (A.a t₀)) (w (A.b t₀)) = u (A.a t₀) := max_eq_left hgt.le
    have h2 : w (A.b s) ≤ max (u (A.a t₀)) (w (A.b s)) := le_max_right _ _
    rw [h1] at hmax
    linarith

/-! ### The main output -/

/-- **Venkat §4.8 over `ℚ`.**  With the four moment identities of `S` and `T` as hypotheses:
the top eigenvalue `λ = l₁l₂` is at most `1`, and when it equals `1` there is a *monic* quadratic
`n² + g·n` whose `T`-average matches it at every marked point.  (plan_A §8.4(iii); the limit
argument of Venkat §4.8 is replaced by `abs_mu_le` and `shift_zero`.) -/
theorem main {b1 a1 d1 c1 l1 b2 a2 d2 c2 l2 : ℚ}
    (hS1 : ∀ i, 1 ≤ i → i ≤ A.k → A.S lev1 i = b1 + a1 * i)
    (hS2 : ∀ i, 1 ≤ i → i ≤ A.k → A.S lev2 i = d1 + c1 * i + l1 * (i : ℚ) ^ 2)
    (hT1 : ∀ j, 1 ≤ j → j ≤ A.l → A.T lev1 j = b2 + a2 * j)
    (hT2 : ∀ j, 1 ≤ j → j ≤ A.l → A.T lev2 j = d2 + c2 * j + l2 * (j : ℚ) ^ 2) :
    l1 * l2 ≤ 1 ∧ (l1 * l2 = 1 → ∃ g : ℚ, ∀ t ∈ A.E,
      ((A.a t : ℚ) ^ 2 + g * (A.a t))
        = l2 * (A.b t : ℚ) ^ 2 + (c2 + g * a2) * (A.b t) + (d2 + g * b2)) := by
  classical
  set α := a1 * a2 with hαdef
  set β := a2 * b1 + b2 with hβdef
  set γ := l2 * c1 + c2 * a1 with hγdef
  set δ := l2 * d1 + c2 * b1 + d2 with hδdef
  set lam := l1 * l2 with hlamdef
  have hk3 : (3 : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast A.hk
  -- the two base moments of `MM`
  have hMM1 : ∀ i, 1 ≤ i → i ≤ A.k → A.MM lev1 i = α * i + β := by
    intro i hi1 hik
    rw [MM, A.S_affine (A.T lev1) lev2 lev1 0 a2 b2
      (fun j hj1 hjl => by rw [hT1 j hj1 hjl]; simp only [lev1_apply, lev2_apply]; ring)
      hi1 hik, hS1 i hi1 hik, hαdef, hβdef]
    ring
  have hMM2 : ∀ i, 1 ≤ i → i ≤ A.k → A.MM lev2 i = lam * (i : ℚ) ^ 2 + γ * i + δ := by
    intro i hi1 hik
    rw [MM, A.S_affine (A.T lev2) lev2 lev1 l2 c2 d2
      (fun j hj1 hjl => by rw [hT2 j hj1 hjl]; simp only [lev1_apply, lev2_apply]; ring)
      hi1 hik, hS1 i hi1 hik, hS2 i hi1 hik, hlamdef, hγdef, hδdef]
    ring
  -- `MM` on an arbitrary quadratic
  have hMMq : ∀ (v : ℕ → ℚ) (e2 e1 e0 : ℚ),
      (∀ n, 1 ≤ n → n ≤ A.k → v n = e2 * (n : ℚ) ^ 2 + e1 * (n : ℚ) + e0) →
      ∀ i, 1 ≤ i → i ≤ A.k →
        A.MM v i = e2 * (lam * (i : ℚ) ^ 2 + γ * i + δ) + e1 * (α * i + β) + e0 := by
    intro v e2 e1 e0 hv i hi1 hik
    rw [A.MM_affine v lev2 lev1 e2 e1 e0
      (fun n hn1 hnk => by rw [hv n hn1 hnk]; simp only [lev1_apply, lev2_apply]) hi1 hik,
      hMM1 i hi1 hik, hMM2 i hi1 hik]
  -- (0) `α ≤ 1`
  have hαle : α ≤ 1 := by
    rcases eq_or_ne α 1 with h1 | h1
    · exact le_of_eq h1
    · have hαne : α - 1 ≠ 0 := sub_ne_zero.mpr h1
      obtain ⟨c, hcfix⟩ : ∃ c : ℚ, β + c = α * c := by
        refine ⟨β / (α - 1), ?_⟩
        have h : β / (α - 1) * (α - 1) = β := by field_simp
        linear_combination -h
      set v : ℕ → ℚ := fun n => (n : ℚ) + c with hvdef
      have hev : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = α * v i := by
        intro i hi1 hik
        rw [hMMq v 0 1 c (fun n _ _ => by simp only [hvdef]; ring) i hi1 hik]
        simp only [hvdef]
        linear_combination hcfix
      have hne : ∃ i, 1 ≤ i ∧ i ≤ A.k ∧ v i ≠ 0 := by
        by_contra hc2
        push_neg at hc2
        have e1 := hc2 1 (by omega) (by have := A.hk; omega)
        have e2 := hc2 2 (by omega) (by have := A.hk; omega)
        simp only [hvdef] at e1 e2
        norm_num at e1 e2
        linarith
      exact le_trans (le_abs_self α) (A.abs_mu_le hev hne)
  -- (1) `λ ≤ 1`
  have hlamle : lam ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hlam1 : lam - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
    have hlamα : lam - α ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
    obtain ⟨g, hgfix⟩ : ∃ g : ℚ, γ + g * α = lam * g := by
      refine ⟨γ / (lam - α), ?_⟩
      have h : γ / (lam - α) * (lam - α) = γ := by field_simp
      linear_combination -h
    obtain ⟨c, hcfix⟩ : ∃ c : ℚ, δ + g * β + c = lam * c := by
      refine ⟨(δ + g * β) / (lam - 1), ?_⟩
      have h : (δ + g * β) / (lam - 1) * (lam - 1) = δ + g * β := by field_simp
      linear_combination -h
    set v : ℕ → ℚ := fun n => (n : ℚ) ^ 2 + g * (n : ℚ) + c with hvdef
    have hev : ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = lam * v i := by
      intro i hi1 hik
      rw [hMMq v 1 g c (fun n _ _ => by simp only [hvdef]; ring) i hi1 hik]
      simp only [hvdef]
      linear_combination (i : ℚ) * hgfix + hcfix
    have hne : ∃ i, 1 ≤ i ∧ i ≤ A.k ∧ v i ≠ 0 := by
      by_contra hc2
      push_neg at hc2
      have e1 := hc2 1 (by omega) (by have := A.hk; omega)
      have e2 := hc2 2 (by omega) (by have := A.hk; omega)
      have e3 := hc2 3 (by omega) (by have := A.hk; omega)
      simp only [hvdef] at e1 e2 e3
      norm_num at e1 e2 e3
      linarith
    have := le_trans (le_abs_self lam) (A.abs_mu_le hev hne)
    linarith
  refine ⟨hlamle, fun hlam1 => ?_⟩
  -- (2) the monic fixed quadratic
  have hfix : ∃ g : ℚ, γ + g * α = g ∧ δ + g * β = 0 := by
    rcases eq_or_ne α 1 with hα1 | hα1
    · -- `α = 1`: `β = 0`, then `γ = δ = 0`
      have hβ0 : β = 0 := by
        refine A.shift_zero (v := lev1) (c := β) (fun i hi1 hik => ?_)
        rw [hMM1 i hi1 hik, hα1]
        simp only [lev1_apply]
        ring
      have hMM1' : ∀ i, 1 ≤ i → i ≤ A.k → A.MM lev1 i = (i : ℚ) := by
        intro i hi1 hik
        rw [hMM1 i hi1 hik, hα1, hβ0]; ring
      have hMMaff : ∀ (v : ℕ → ℚ) (e1 e0 : ℚ),
          (∀ n, 1 ≤ n → n ≤ A.k → v n = e1 * (n : ℚ) + e0) →
          ∀ i, 1 ≤ i → i ≤ A.k → A.MM v i = e1 * (i : ℚ) + e0 := by
        intro v e1 e0 hv i hi1 hik
        rw [A.MM_affine v lev2 lev1 0 e1 e0
          (fun n hn1 hnk => by rw [hv n hn1 hnk]; simp only [lev1_apply, lev2_apply]; ring)
          hi1 hik, hMM1' i hi1 hik]
        ring
      have hk1 : (1 : ℕ) ≤ A.k := by have := A.hk; omega
      -- right endpoint: `MM (n²) (k) = k²`
      have hR : γ * (A.k : ℚ) + δ = 0 := by
        have hup : A.MM lev2 A.k ≤ (A.k : ℚ) ^ 2 := by
          have h := A.MM_mono (v := lev2) (v' := fun _ => (A.k : ℚ) ^ 2) (fun i hi1 hik => ?_) A.k
          · rwa [A.MM_const (fun _ => (A.k : ℚ) ^ 2) ((A.k : ℚ) ^ 2) (fun _ _ _ => rfl) hk1
              (le_refl A.k)] at h
          · have hiq : (i : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast hik
            have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have hlo : (A.k : ℚ) ^ 2 ≤ A.MM lev2 A.k := by
          have h := A.MM_mono (v := fun n => 2 * (A.k : ℚ) * (n : ℚ) - (A.k : ℚ) ^ 2)
            (v' := lev2) (fun i hi1 hik => ?_) A.k
          · rw [hMMaff (fun n => 2 * (A.k : ℚ) * (n : ℚ) - (A.k : ℚ) ^ 2) (2 * (A.k : ℚ))
              (-(A.k : ℚ) ^ 2) (fun n _ _ => by ring) A.k hk1 (le_refl A.k)] at h
            calc (A.k : ℚ) ^ 2 = 2 * (A.k : ℚ) * (A.k : ℚ) + -(A.k : ℚ) ^ 2 := by ring
              _ ≤ _ := h
          · have hiq : (i : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast hik
            have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have heq : A.MM lev2 A.k = (A.k : ℚ) ^ 2 := le_antisymm hup hlo
        rw [hMM2 A.k hk1 (le_refl A.k), hlam1, one_mul] at heq
        linarith
      -- left endpoint: `MM (n²) (1) = 1`
      have hL : γ + δ = 0 := by
        have hlo : (1 : ℚ) ≤ A.MM lev2 1 := by
          have h := A.MM_mono (v := fun _ => (1 : ℚ)) (v' := lev2) (fun i hi1 hik => ?_) 1
          · rwa [A.MM_const (fun _ => (1 : ℚ)) 1 (fun _ _ _ => rfl) (le_refl 1) hk1] at h
          · have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have hup : A.MM lev2 1 ≤ 1 := by
          have h := A.MM_mono (v := lev2)
            (v' := fun n => ((A.k : ℚ) + 1) * (n : ℚ) - (A.k : ℚ)) (fun i hi1 hik => ?_) 1
          · rw [hMMaff (fun n => ((A.k : ℚ) + 1) * (n : ℚ) - (A.k : ℚ)) ((A.k : ℚ) + 1)
              (-(A.k : ℚ)) (fun n _ _ => by ring) 1 (le_refl 1) hk1] at h
            calc A.MM lev2 1 ≤ ((A.k : ℚ) + 1) * ((1 : ℕ) : ℚ) + -(A.k : ℚ) := h
              _ = 1 := by push_cast; ring
          · have hiq : (i : ℚ) ≤ (A.k : ℚ) := by exact_mod_cast hik
            have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
            simp only [lev2_apply]
            nlinarith
        have heq : A.MM lev2 1 = 1 := le_antisymm hup hlo
        rw [hMM2 1 (le_refl 1) hk1, hlam1, one_mul] at heq
        push_cast at heq
        linarith
      have hγ0 : γ = 0 := by
        have hmul : γ * ((A.k : ℚ) - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact h
        · exfalso; rw [sub_eq_zero] at h; linarith
      have hδ0 : δ = 0 := by linarith
      exact ⟨0, by rw [hγ0]; ring, by rw [hδ0]; ring⟩
    · -- `α ≠ 1`
      have hαne : (1 : ℚ) - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
      set g := γ / (1 - α) with hgdef
      have hgfix : γ + g * α = g := by
        have h : γ / (1 - α) * (1 - α) = γ := by field_simp
        rw [hgdef]
        linear_combination -h
      refine ⟨g, hgfix, ?_⟩
      refine A.shift_zero (v := fun n => (n : ℚ) ^ 2 + g * (n : ℚ)) (c := δ + g * β)
        (fun i hi1 hik => ?_)
      rw [hMMq (fun n => (n : ℚ) ^ 2 + g * (n : ℚ)) 1 g 0 (fun n _ _ => by ring) i hi1 hik, hlam1]
      linear_combination (i : ℚ) * hgfix
  obtain ⟨g, hgfix, hg0⟩ := hfix
  refine ⟨g, ?_⟩
  set u : ℕ → ℚ := fun n => (n : ℚ) ^ 2 + g * (n : ℚ) with hudef
  set w : ℕ → ℚ := fun j => l2 * (j : ℚ) ^ 2 + (c2 + g * a2) * (j : ℚ) + (d2 + g * b2) with hwdef
  have hwT : ∀ j, 1 ≤ j → j ≤ A.l → w j = A.T u j := by
    intro j hj1 hjl
    rw [A.T_affine u lev2 lev1 1 g 0
      (fun n _ _ => by simp only [hudef, lev1_apply, lev2_apply]; ring) hj1 hjl,
      hT1 j hj1 hjl, hT2 j hj1 hjl]
    simp only [hwdef]
    ring
  have huS : ∀ i, 1 ≤ i → i ≤ A.k → u i = A.S w i := by
    intro i hi1 hik
    have hfixi : A.MM u i = u i := by
      rw [hMMq u 1 g 0 (fun n _ _ => by simp only [hudef]; ring) i hi1 hik, hlam1]
      simp only [hudef]
      linear_combination (i : ℚ) * hgfix + hg0
    rw [← hfixi, MM, A.S_congr (w' := w) (fun j hj1 hjl => (hwT j hj1 hjl).symm) i]
  exact A.avg_eq huS hwT

end Avg

end JSP773.EqB.M3A
