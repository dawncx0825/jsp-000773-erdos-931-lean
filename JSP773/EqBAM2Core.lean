import JSP773.EqBAM1Wt

/-!
# Appendix A, shared core: the `Sys` / `Tr` combinatorial packaging (plan_A §8.2)

plan_A §8.2 (ruled in over the earlier `Strict.Pack` idea by §9.1, third row: "`Strict.Pack` 绑在
`marks f k` / 多项式纤维 `f − C x` 上，M2 用不上；改用 §8.2 的 `Sys`/`Tr` 纯组合核心 … **请以 §8.2
为准**") asks for the "extremal configuration ⟹ contradiction" step in a form that contains no
polynomials, so that the one-pole and the two-pole strict bounds factor through *one* summation.

`Sys ι k ℓ M N` is that data: a finite set `E` of marked points, an `f`-level `idx t < k`, a
`g`-level `jdx t < ℓ`, a local degree `qq t ≥ 1`, with

* every `f`-level carrying exactly `M` points (`hlevel`; `M = m` for one pole, `M = 2m` for two),
* every `g`-level carrying at most `N` points with multiplicity (`hglevel`; `N = n` resp. `2n`),
* the extremal relation `(ℓ-1)·N = k·M` (`hdeg`).

`Tr S κ` is the analytic input: the fibre sums `S₂` of `rv² ` are discretely convex *with a slack
`κ·(k-1)·a·(k-1-a)`* (`conv`), the fibre sums `S₁` of `rv` are affine (`lin`), and `rv = ±1`
happens at most `M` times each (`one`, `neg_one`).  `κ = 0` for one pole; `κ = 2m³c² > 0` for two
poles (plan_A §8.3(i), `JSP773.EqB.LTr.hsum_two`, `EqBAM2CoreCx.kappa_pos`).

What each declaration serves:

| declaration | plan_A step |
|---|---|
| `Sys`, `Tr`, `rv`, `S1`, `S2` | §8.2, the abstract packaging |
| `Sys.abs_rv_le` / `S2_endpoint_le` | A §2, the endpoint bound `\|r\| ≤ B = (ℓ-1)!/(k-1)!` |
| `Tr.S2_le` | A §2 + §8.3(iii), `S₂(a) ≤ M·B² − κ·a·(k-1-a)` (strict inside for `κ > 0`) |
| `Sys.sum_phi_f_ge` | A §2, Jensen on each `f`-fibre (`Strict.inv_abs_ge`) |
| `Sys.sum_phi_g_le`, `.sum_phi_g_lt` | A §2, the exact/deficient `g`-count |
| `Sys.false_of_lt` | **A §2 in full: `ℓ < k`** (M2's main branch) |
| `Sys.affine` | A §3/§4, `lin` in telescoped form |
| `Sys.toCfg` | the one-pole equal-length case: hands `k = ℓ`, `κ = 0` to `EqBA1.Cfg` |
| `Sys.false_of_weights` | **A §4 for `k = ℓ` with `κ > 0`** (M2's equal branch); same weight data as `EqBA1.Cfg.false_of_weights`, but the single strict step of the chain comes from `κ` on the `f`-side instead of the unmatched point on the `g`-side |

Strictness is `0 < κ ∨ S.GDeficient`; plan_A §8.2 notes it cannot be dropped — at `(k, ℓ) = (4, 3)`
the inequality `2^{k-ℓ} ≥ k/(ℓ-1)` is an equality — and that `hk : ℓ ≤ k` cannot be dropped either
(the Pell configuration with the roles swapped is a genuine `Sys` with `κ > 0` at `(k, ℓ) = (3, 4)`).

Everything here is pure `ℚ`-combinatorics: no field `𝕜`, no `cx`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqBA2

open Finset

variable {ι : Type*}

/-! ### The data -/

/-- **plan_A §8.2.**  The combinatorial shadow of an extremal configuration: a marked set with an
`f`-level, a `g`-level and a local degree at each point, exact `f`-fibres of size `M`, `g`-fibres
of weight at most `N`, and the extremal degree relation. -/
structure Sys (ι : Type*) (k ℓ M N : ℕ) where
  /-- The marked set (the `f`-marked points). -/
  E : Finset ι
  /-- The `f`-level, `0`-based: `idx t = i - 1` for the pencil member `A i`. -/
  idx : ι → ℕ
  /-- The `g`-level, `0`-based. -/
  jdx : ι → ℕ
  /-- The local degree of `g` at the point (`1 + ord` of `Δ_G`). -/
  qq : ι → ℕ
  hℓ : 3 ≤ ℓ
  hk : ℓ ≤ k
  hM : 1 ≤ M
  hidx : ∀ t ∈ E, idx t < k
  hjdx : ∀ t ∈ E, jdx t < ℓ
  hq : ∀ t ∈ E, 1 ≤ qq t
  /-- Every `f`-level carries exactly `M` marked points (`f` unramified on `E`). -/
  hlevel : ∀ a < k, (E.filter fun t => idx t = a).card = M
  /-- Every `g`-level carries at most `N` points counted with the local degree. -/
  hglevel : ∀ b < ℓ, ∑ t ∈ E.filter (fun t => jdx t = b), (qq t : ℚ) ≤ (N : ℚ)
  /-- The extremal degree relation `(ℓ-1)·N = k·M`. -/
  hdeg : (ℓ - 1) * N = k * M

/-- The normalising constant `B = (ℓ-1)!/(k-1)!` of Appendix A §2 (`= 1` when `k = ℓ`). -/
def nrm (k ℓ : ℕ) : ℚ := (((ℓ - 1).factorial : ℕ) : ℚ) / (((k - 1).factorial : ℕ) : ℚ)

lemma nrm_pos {k ℓ : ℕ} : 0 < nrm k ℓ := by
  rw [nrm]
  have h1 : (0 : ℚ) < (((ℓ - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (ℓ - 1)
  have h2 : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  positivity

lemma nrm_self (k : ℕ) : nrm k k = 1 := by
  rw [nrm, div_self]
  have : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by exact_mod_cast Nat.factorial_pos (k - 1)
  exact ne_of_gt this

namespace Sys

variable {k ℓ M N : ℕ}

/-- **plan_A §8.2**, the local value: `rv t = dP ℓ (jdx t) / (dP k (idx t) · qq t)`.  This is the
value of `H` at a marked point — one pole: `H = c(X-t₀)f'`; two poles: `H = c·Δ_F/X^m`
(`JSP773.EqB.LTr.hval`, plan_A §2.1(d), §8.3(iv)). -/
def rv (S : Sys ι k ℓ M N) (t : ι) : ℚ :=
  (Strict.dP ℓ (S.jdx t) : ℚ) / ((Strict.dP k (S.idx t) : ℚ) * (S.qq t : ℚ))

/-- `S₁(a) = ∑_{idx = a} rv`, the fibre sum of plan_A §8.2 (`M₁` of Appendix A §1). -/
def S1 (S : Sys ι k ℓ M N) (a : ℕ) : ℚ := ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.rv t

/-- `S₂(a) = ∑_{idx = a} rv²` (`M₂` of Appendix A §1). -/
def S2 (S : Sys ι k ℓ M N) (a : ℕ) : ℚ := ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.rv t ^ 2

/-- One `g`-level carries *strictly* fewer than `N` points: the strictness source of the one-pole
argument (the unmatched point `t₀` of A §5). -/
def GDeficient (S : Sys ι k ℓ M N) : Prop :=
  ∃ b < ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) < (N : ℚ)

lemma hk3 (S : Sys ι k ℓ M N) : 3 ≤ k := le_trans S.hℓ S.hk

lemma kQ_sub_one_pos (S : Sys ι k ℓ M N) : (0 : ℚ) < (k : ℚ) - 1 := by
  have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast S.hk3
  linarith

/-- The weight of Appendix A §2: `φ t = qq t / |dP ℓ (jdx t)|`.  Its `f`-grouping produces the
Jensen bound, its `g`-grouping the exact count. -/
def phi (S : Sys ι k ℓ M N) (t : ι) : ℚ := (S.qq t : ℚ) / |(Strict.dP ℓ (S.jdx t) : ℚ)|

/-! ### Basic properties of `rv` -/

lemma qq_pos (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) : (0 : ℚ) < (S.qq t : ℚ) := by
  have := S.hq t ht; exact_mod_cast this

lemma rv_ne_zero (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) : S.rv t ≠ 0 := by
  rw [rv]
  exact div_ne_zero (Strict.dP_ne_zero (S.hjdx t ht))
    (mul_ne_zero (Strict.dP_ne_zero (S.hidx t ht)) (ne_of_gt (S.qq_pos ht)))

lemma abs_rv (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) :
    |S.rv t| = |(Strict.dP ℓ (S.jdx t) : ℚ)| / (|(Strict.dP k (S.idx t) : ℚ)| * (S.qq t : ℚ)) := by
  rw [rv, abs_div, abs_mul, abs_of_pos (S.qq_pos ht)]

/-- **Appendix A §2, the endpoint bound.**  At the two extreme `f`-levels `|dP k a| = (k-1)!`, so
`|rv| ≤ (ℓ-1)!/(k-1)! = B`. -/
theorem abs_rv_le (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E)
    (ha : S.idx t = 0 ∨ S.idx t = k - 1) : |S.rv t| ≤ nrm k ℓ := by
  have hi := S.hidx t ht
  have hj := S.hjdx t ht
  have hq := S.qq_pos ht
  have hq1 : (1 : ℚ) ≤ (S.qq t : ℚ) := by exact_mod_cast S.hq t ht
  have hD : |(Strict.dP k (S.idx t) : ℚ)| = (((k - 1).factorial : ℕ) : ℚ) := by
    rw [Strict.abs_dP hi]
    rcases ha with h | h <;> rw [h] <;> simp
  have hA : |(Strict.dP ℓ (S.jdx t) : ℚ)| ≤ (((ℓ - 1).factorial : ℕ) : ℚ) := by
    rw [Strict.abs_dP hj]
    exact_mod_cast Strict.fact_mul_le (show S.jdx t ≤ ℓ - 1 by omega)
  have hkf : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  have hlf : (0 : ℚ) ≤ (((ℓ - 1).factorial : ℕ) : ℚ) := by positivity
  have h1 : |(Strict.dP ℓ (S.jdx t) : ℚ)| * (((k - 1).factorial : ℕ) : ℚ)
      ≤ (((ℓ - 1).factorial : ℕ) : ℚ) * (((k - 1).factorial : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right hA hkf.le
  have h3 : (((k - 1).factorial : ℕ) : ℚ)
      ≤ (((k - 1).factorial : ℕ) : ℚ) * (S.qq t : ℚ) := by nlinarith [hq1, hkf]
  have h2 := mul_le_mul_of_nonneg_left h3 hlf
  rw [S.abs_rv ht, hD, nrm, div_le_div_iff₀ (by positivity) hkf]
  linarith

/-- `S₂` at the two extreme levels is at most `M·B²`. -/
theorem S2_endpoint_le (S : Sys ι k ℓ M N) {a : ℕ} (ha : a = 0 ∨ a = k - 1) :
    S.S2 a ≤ (M : ℚ) * nrm k ℓ ^ 2 := by
  have hk3 := S.hk3
  have hak : a < k := by rcases ha with rfl | rfl <;> omega
  have hb : ∀ t ∈ S.E.filter (fun t => S.idx t = a), S.rv t ^ 2 ≤ nrm k ℓ ^ 2 := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htE, hta⟩
    have h := S.abs_rv_le htE (by rcases ha with rfl | rfl <;> simp [hta])
    nlinarith [abs_nonneg (S.rv t), sq_abs (S.rv t), nrm_pos (k := k) (ℓ := ℓ)]
  have := Finset.sum_le_card_nsmul _ _ _ hb
  rw [S.hlevel a hak, nsmul_eq_mul] at this
  exact this

end Sys

/-! ### The analytic input -/

/-- **plan_A §8.2.**  The trace data: convexity of `S₂` with slack `κ`, affineness of `S₁`, and the
two `|rv| = 1` counts.  `κ = 0` for one pole; `κ = 2m³c² > 0` for two poles. -/
structure Tr {ι : Type*} {k ℓ M N : ℕ} (S : Sys ι k ℓ M N) (κ : ℚ) : Prop where
  /-- A §2: the slack is nonnegative. -/
  kappa_nonneg : 0 ≤ κ
  /-- A §2 (`Strict.trace_convex` for one pole, `LTr.hsum_two` for two): discrete convexity of
  `S₂`, with the slack `κ·(k-1)·a·(k-1-a)` coming from the `x²`-coefficient `κ₀` of `S₂`. -/
  conv : ∀ a < k, ((k : ℚ) - 1) * S.S2 a + κ * ((k : ℚ) - 1) * a * ((k : ℚ) - 1 - a)
      ≤ ((k : ℚ) - 1 - a) * S.S2 0 + a * S.S2 (k - 1)
  /-- A §1 (`Fibre.fsum_affine` for one pole, `LTr.hsum_one` for two): `S₁` is affine, stated as a
  vanishing second difference.  Only the `k = ℓ = 3` branch of A §3 uses it. -/
  lin : ∀ a, a + 2 < k → S.S1 a - 2 * S.S1 (a + 1) + S.S1 (a + 2) = 0
  /-- A §3/§4: `H - 1` has at most `M` roots. -/
  one : (S.E.filter fun t => S.rv t = 1).card ≤ M
  /-- A §3/§4: `H + 1` has at most `M` roots. -/
  neg_one : (S.E.filter fun t => S.rv t = -1).card ≤ M

namespace Tr

variable {k ℓ M N : ℕ} {S : Sys ι k ℓ M N} {κ : ℚ}

/-- **A §2 + plan_A §8.3(iii).**  Convexity plus the endpoint bound: at level `a` the fibre sum of
`rv²` falls short of `M·B²` by `κ·a·(k-1-a)` — strictly, at every interior level, when `κ > 0`.
This is the two-pole strictness source, and it replaces the one-pole unmatched point. -/
theorem S2_le (T : Tr S κ) {a : ℕ} (ha : a < k) :
    S.S2 a ≤ (M : ℚ) * nrm k ℓ ^ 2 - κ * a * ((k : ℚ) - 1 - a) := by
  have hk1 := S.kQ_sub_one_pos
  have haQ : (a : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast ha
  have haQ0 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have e0 := S.S2_endpoint_le (a := 0) (Or.inl rfl)
  have eN := S.S2_endpoint_le (a := k - 1) (Or.inr rfl)
  have hc := T.conv a ha
  have h3 : ((k : ℚ) - 1) * (S.S2 a + κ * a * ((k : ℚ) - 1 - a))
      ≤ ((k : ℚ) - 1) * ((M : ℚ) * nrm k ℓ ^ 2) := by nlinarith [e0, eN, hc]
  have := le_of_mul_le_mul_left h3 hk1
  linarith

end Tr

namespace Sys

variable {k ℓ M N : ℕ}

/-! ### The summation of Appendix A §2 -/

private lemma finset_amgm {T : Finset ι} (r : ι → ℚ) {B : ℚ} (hB : 0 < B)
    (hr : ∀ t ∈ T, r t ≠ 0) :
    (T.card : ℚ) * (3 / (2 * B)) - (∑ t ∈ T, r t ^ 2) / (2 * B ^ 3) ≤ ∑ t ∈ T, 1 / |r t| := by
  have h := Finset.sum_le_sum (fun t ht => Strict.inv_abs_ge (hr t ht) hB)
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]

lemma phi_eq (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) :
    S.phi t = (1 / |(Strict.dP k (S.idx t) : ℚ)|) * (1 / |S.rv t|) := by
  have hq := S.qq_pos ht
  have hA : |(Strict.dP ℓ (S.jdx t) : ℚ)| ≠ 0 := abs_ne_zero.mpr (Strict.dP_ne_zero (S.hjdx t ht))
  have hD : |(Strict.dP k (S.idx t) : ℚ)| ≠ 0 := abs_ne_zero.mpr (Strict.dP_ne_zero (S.hidx t ht))
  rw [phi, S.abs_rv ht]
  field_simp

/-- The `f`-grouping of `φ`: one Jensen bound per `f`-fibre (`Strict.inv_abs_ge`, A §2), with the
`κ`-gain kept at the interior level `a = 1`. -/
theorem sum_phi_f_ge (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) :
    (M : ℚ) / nrm k ℓ * (∑ a ∈ range k, 1 / |(Strict.dP k a : ℚ)|)
        + (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3))
      ≤ ∑ t ∈ S.E, S.phi t := by
  classical
  have hB := nrm_pos (k := k) (ℓ := ℓ)
  have hk3 := S.hk3
  -- per-fibre Jensen with the `κ` gain
  have hfib : ∀ a < k, (M : ℚ) / nrm k ℓ + κ * a * ((k : ℚ) - 1 - a) / (2 * nrm k ℓ ^ 3)
      ≤ ∑ t ∈ S.E.filter (fun t => S.idx t = a), 1 / |S.rv t| := by
    intro a ha
    have h := finset_amgm (T := S.E.filter (fun t => S.idx t = a)) S.rv hB
      (fun t ht => S.rv_ne_zero (mem_filter.mp ht).1)
    rw [S.hlevel a ha] at h
    have h2 := T.S2_le ha
    have h3 : (S.S2 a) / (2 * nrm k ℓ ^ 3)
        ≤ ((M : ℚ) * nrm k ℓ ^ 2 - κ * a * ((k : ℚ) - 1 - a)) / (2 * nrm k ℓ ^ 3) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (M : ℚ) * (3 / (2 * nrm k ℓ))
        - ((M : ℚ) * nrm k ℓ ^ 2 - κ * a * ((k : ℚ) - 1 - a)) / (2 * nrm k ℓ ^ 3)
        = (M : ℚ) / nrm k ℓ + κ * a * ((k : ℚ) - 1 - a) / (2 * nrm k ℓ ^ 3) := by
      field_simp
      ring
    rw [S2] at h3
    linarith
  -- group `φ` by `f`-level
  have hgroup : ∑ a ∈ range k, ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.phi t
      = ∑ t ∈ S.E, S.phi t :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hidx t ht)) _
  rw [← hgroup]
  -- each level: `∑ φ = (1/|dP k a|) · ∑ 1/|rv|`
  have hlev : ∀ a ∈ range k, (M : ℚ) / nrm k ℓ * (1 / |(Strict.dP k a : ℚ)|)
      + (if a = 1 then (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3))
          else 0)
      ≤ ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.phi t := by
    intro a ha
    have ha' := mem_range.mp ha
    have hD : (0 : ℚ) < 1 / |(Strict.dP k a : ℚ)| := by
      have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := k) (i := a) ha')
      positivity
    have he : ∑ t ∈ S.E.filter (fun t => S.idx t = a), S.phi t
        = (1 / |(Strict.dP k a : ℚ)|) * ∑ t ∈ S.E.filter (fun t => S.idx t = a), 1 / |S.rv t| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases mem_filter.mp ht with ⟨htE, hta⟩
      rw [S.phi_eq htE, hta]
    rw [he]
    have hj := hfib a ha'
    have hmul := mul_le_mul_of_nonneg_left hj hD.le
    by_cases h1 : a = 1
    · subst h1
      refine le_trans (le_of_eq ?_) hmul
      have : ((1 : ℕ) : ℚ) = 1 := by norm_num
      rw [if_pos rfl, this]
      ring
    · rw [if_neg h1, add_zero]
      refine le_trans ?_ hmul
      have hnn : 0 ≤ κ * a * ((k : ℚ) - 1 - a) / (2 * nrm k ℓ ^ 3) := by
        have h5 : (0 : ℚ) ≤ (k : ℚ) - 1 - a := by
          have : (a : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast ha'
          linarith
        have := T.kappa_nonneg
        have h6 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
        positivity
      nlinarith [hD]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hlev)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' (range k) 1
    (fun _ => (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3))),
    if_pos (mem_range.mpr (by omega))]

/-- The `g`-grouping of `φ`: the exact count `∑ φ ≤ N·∑ 1/|dP ℓ b|`. -/
theorem sum_phi_g_le (S : Sys ι k ℓ M N) :
    ∑ t ∈ S.E, S.phi t ≤ (N : ℚ) * ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)| := by
  classical
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = ∑ t ∈ S.E, S.phi t :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' := mem_range.mp hb
  have hD : (0 : ℚ) < 1 / |(Strict.dP ℓ b : ℚ)| := by
    have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := ℓ) (i := b) hb')
    positivity
  have he : ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = (1 / |(Strict.dP ℓ b : ℚ)|) * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases mem_filter.mp ht with ⟨_, htb⟩
    rw [phi, htb]
    ring
  rw [he, mul_comm (N : ℚ)]
  exact mul_le_mul_of_nonneg_left (S.hglevel b hb') hD.le

/-- The deficient version: if one `g`-level misses a point, the count is strict. -/
theorem sum_phi_g_lt (S : Sys ι k ℓ M N) (hdef : S.GDeficient) :
    ∑ t ∈ S.E, S.phi t < (N : ℚ) * ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)| := by
  classical
  obtain ⟨b₀, hb₀, hlt⟩ := hdef
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = ∑ t ∈ S.E, S.phi t :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  have hD : ∀ b < ℓ, (0 : ℚ) < 1 / |(Strict.dP ℓ b : ℚ)| := by
    intro b hb
    have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := ℓ) (i := b) hb)
    positivity
  have he : ∀ b < ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), S.phi t
      = (1 / |(Strict.dP ℓ b : ℚ)|) * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    intro b _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases mem_filter.mp ht with ⟨_, htb⟩
    rw [phi, htb]
    ring
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun b hb => ?_) ⟨b₀, mem_range.mpr hb₀, ?_⟩
  · have hb' := mem_range.mp hb
    rw [he b hb', mul_comm (N : ℚ)]
    exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hD b hb').le
  · rw [he b₀ hb₀, mul_comm (N : ℚ)]
    exact mul_lt_mul_of_pos_left hlt (hD b₀ hb₀)

/-- **Appendix A §2 in full (plan_A §8.2, first segment): the branch `ℓ < k`.**

Both strictness sources work: `κ > 0` (two poles — the interior levels of `S₂` are strictly below
the endpoint interpolation) or a deficient `g`-level (one pole — the unmatched point `t₀`).
The closing arithmetic is the cloud's `Strict.final_arith`, which is where `ℓ < k` is used. -/
theorem false_of_lt (S : Sys ι k ℓ M N) (hkl : ℓ < k) {κ : ℚ} (T : Tr S κ)
    (hstr : 0 < κ ∨ S.GDeficient) : False := by
  classical
  have hB := nrm_pos (k := k) (ℓ := ℓ)
  have hk3 := S.hk3
  have hl3 := S.hℓ
  have hsumk : ∑ a ∈ range k, 1 / |(Strict.dP k a : ℚ)|
      = 2 ^ (k - 1) / (((k - 1).factorial : ℕ) : ℚ) := by
    have := Strict.sum_inv_abs_dP (k - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hsuml : ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)|
      = 2 ^ (ℓ - 1) / (((ℓ - 1).factorial : ℕ) : ℚ) := by
    have := Strict.sum_inv_abs_dP (ℓ - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hd1 : (0 : ℚ) < 1 / |(Strict.dP k 1 : ℚ)| := by
    have := abs_ne_zero.mpr (Strict.dP_ne_zero (n := k) (i := 1) (by omega))
    positivity
  have hf := S.sum_phi_f_ge T
  -- strictness
  have hmain : (M : ℚ) / nrm k ℓ * (∑ a ∈ range k, 1 / |(Strict.dP k a : ℚ)|)
      < (N : ℚ) * ∑ b ∈ range ℓ, 1 / |(Strict.dP ℓ b : ℚ)| := by
    rcases hstr with hκ | hdef
    · have hgain : 0 < (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3)) := by
        have hk2 : (0 : ℚ) < (k : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
          linarith
        positivity
      have hg := S.sum_phi_g_le
      linarith
    · have hgain : 0 ≤ (1 / |(Strict.dP k 1 : ℚ)|) * (κ * ((k : ℚ) - 2) / (2 * nrm k ℓ ^ 3)) := by
        have hk2 : (0 : ℚ) ≤ (k : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
          linarith
        have := T.kappa_nonneg
        positivity
      have hg := S.sum_phi_g_lt hdef
      linarith
  -- unwind `B = (ℓ-1)!/(k-1)!`
  have hkf : (0 : ℚ) < (((k - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  have hlf : (0 : ℚ) < (((ℓ - 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (ℓ - 1)
  rw [hsumk, hsuml] at hmain
  have he : (M : ℚ) / nrm k ℓ * (2 ^ (k - 1) / (((k - 1).factorial : ℕ) : ℚ))
      = (M : ℚ) * 2 ^ (k - 1) / (((ℓ - 1).factorial : ℕ) : ℚ) := by
    rw [nrm]
    field_simp
  rw [he] at hmain
  have hltQ : (M : ℚ) * 2 ^ (k - 1) < (N : ℚ) * 2 ^ (ℓ - 1) := by
    rw [mul_div_assoc'] at hmain
    exact (div_lt_div_iff_of_pos_right hlf).mp hmain
  have hltN : M * 2 ^ (k - 1) < N * 2 ^ (ℓ - 1) := by exact_mod_cast hltQ
  exact Strict.final_arith S.hℓ hkl S.hM S.hdeg hltN

/-! ### The equal-length branches -/

/-- `lin` in telescoped form: `S₁` is affine on the grid (Appendix A §3/§4 consume this shape). -/
theorem affine (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) {a : ℕ} (ha : a < k) :
    S.S1 a = S.S1 0 + a * (S.S1 1 - S.S1 0) := by
  have step : ∀ b, b + 1 < k → S.S1 (b + 1) - S.S1 b = S.S1 1 - S.S1 0 := by
    intro b
    induction b with
    | zero => intro _; norm_num
    | succ b ih =>
      intro hb
      have h := T.lin b (by omega)
      have := ih (by omega)
      linarith
  induction a with
  | zero => norm_num
  | succ a ih =>
    have h1 := step a (by omega)
    have h2 := ih (by omega)
    push_cast
    rw [show S.S1 (a + 1) = S.S1 a + (S.S1 1 - S.S1 0) by linarith, h2]
    ring

/-- The `g`-count in the weighted form `EqBA1.Cfg.hglt` wants (strict, from a deficient level). -/
theorem sum_weight_g_lt (S : Sys ι k ℓ M N) (hdef : S.GDeficient) (w : ℕ → ℚ)
    (hw : ∀ b < ℓ, 0 < w b) :
    ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) < (N : ℚ) * ∑ b ∈ range ℓ, w b := by
  classical
  obtain ⟨b₀, hb₀, hlt⟩ := hdef
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), w (S.jdx t) * (S.qq t : ℚ)
      = ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  have he : ∀ b < ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b), w (S.jdx t) * (S.qq t : ℚ)
      = w b * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    intro b _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun b hb => ?_) ⟨b₀, mem_range.mpr hb₀, ?_⟩
  · have hb' := mem_range.mp hb
    rw [he b hb', mul_comm (N : ℚ)]
    exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hw b hb').le
  · rw [he b₀ hb₀, mul_comm (N : ℚ)]
    exact mul_lt_mul_of_pos_left hlt (hw b₀ hb₀)

/-- **The one-pole equal-length case is driven by the same core.**  At `k = ℓ`, `κ = 0` and a
deficient `g`-level (Appendix A §5's unmatched point), a `Sys` is exactly an `EqBA1.Cfg`, so
`EqBA1.Cfg.false_three` (A §3) and `EqBA1.Cfg.false_of_weights` (A §4) apply. -/
def toCfg (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : κ = 0) (hdef : S.GDeficient) :
    EqBA1.Cfg ι k M N where
  E := S.E
  idx := S.idx
  jdx := S.jdx
  qq := S.qq
  r := S.rv
  hk := S.hℓ
  hm := S.hM
  hdeg := S.hdeg
  hq := S.hq
  hidx := S.hidx
  hjdx := S.hjdx
  hlevel := S.hlevel
  hglt := fun w hw => S.sum_weight_g_lt hdef w hw
  hsq := fun a ha => by
    have := T.S2_le ha
    rw [hκ, nrm_self] at this
    simpa [S2] using (by linarith : S.S2 a ≤ (M : ℚ))
  hconv := fun a ha => by
    have := T.conv a ha
    rw [hκ] at this
    simpa [S2] using (by linarith : ((k : ℚ) - 1) * S.S2 a
      ≤ ((k : ℚ) - 1 - a) * S.S2 0 + a * S.S2 (k - 1))
  haff := fun a ha => by simpa [S1] using S.affine T ha
  hone := T.one
  honeg := T.neg_one
  hr := fun t ht => by
    rw [rv, div_mul_cancel₀]
    exact mul_ne_zero (Strict.dP_ne_zero (S.hidx t ht)) (ne_of_gt (S.qq_pos ht))

/-! ### The weighted count with `κ > 0` (Appendix A §4, two-pole equal-length branch) -/

private lemma sum_levels (S : Sys ι k ℓ M N) (v : ℕ → ℚ) :
    ∑ t ∈ S.E, v (S.idx t) = ∑ a ∈ range k, (M : ℚ) * v a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := S.idx)
    (fun t ht => mem_range.mpr (S.hidx t ht)) (fun t => v (S.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]
      : ∀ t ∈ S.E.filter (fun t => S.idx t = a), v (S.idx t) = v a),
    Finset.sum_const, S.hlevel a (mem_range.mp ha), nsmul_eq_mul]

private lemma sum_levels_sq_lt (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (B : ℕ → ℚ) (hB : ∀ a < k, 0 ≤ B a)
    (hint : ∃ a, 0 < a ∧ a + 1 < k ∧ 0 < B a) :
    ∑ t ∈ S.E, B (S.idx t) * S.rv t ^ 2 < ∑ a ∈ range k, (M : ℚ) * B a := by
  classical
  obtain ⟨a₀, ha₀pos, ha₀lt, ha₀B⟩ := hint
  have hgroup : ∑ a ∈ range k, ∑ t ∈ S.E.filter (fun t => S.idx t = a),
        B (S.idx t) * S.rv t ^ 2 = ∑ t ∈ S.E, B (S.idx t) * S.rv t ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hidx t ht)) _
  have he : ∀ a, ∑ t ∈ S.E.filter (fun t => S.idx t = a), B (S.idx t) * S.rv t ^ 2
      = B a * S.S2 a := by
    intro a
    rw [S2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  have hS2 : ∀ a < k, S.S2 a ≤ (M : ℚ) - κ * a * ((k : ℚ) - 1 - a) := by
    intro a ha
    have h := T.S2_le ha
    rwa [nrm_self, one_pow, mul_one] at h
  have hkey : ∀ a < k, B a * S.S2 a ≤ (M : ℚ) * B a := by
    intro a ha
    have h := hS2 a ha
    have hnn : 0 ≤ κ * a * ((k : ℚ) - 1 - a) := by
      have h5 : (0 : ℚ) ≤ (k : ℚ) - 1 - a := by
        have : (a : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast (show a + 1 ≤ k by omega)
        linarith
      have h6 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
      positivity
    nlinarith [hB a ha, h, hnn]
  have hstrict : B a₀ * S.S2 a₀ < (M : ℚ) * B a₀ := by
    have ha₀k : a₀ < k := by omega
    have h := hS2 a₀ ha₀k
    have hpos : 0 < κ * a₀ * ((k : ℚ) - 1 - a₀) := by
      have h5 : (0 : ℚ) < (k : ℚ) - 1 - a₀ := by
        have : (a₀ : ℚ) + 1 + 1 ≤ (k : ℚ) := by
          exact_mod_cast (show a₀ + 1 + 1 ≤ k by omega)
        linarith
      have h6 : (0 : ℚ) < (a₀ : ℚ) := by exact_mod_cast ha₀pos
      positivity
    nlinarith [ha₀B, h, hpos, mul_pos ha₀B hpos]
  rw [← hgroup]
  refine Finset.sum_lt_sum (fun a ha => ?_) ⟨a₀, mem_range.mpr (by omega), ?_⟩
  · rw [he a]; exact hkey a (mem_range.mp ha)
  · rw [he a₀]; exact hstrict

private lemma card_sq_one (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) :
    ((S.E.filter fun t => S.rv t ^ 2 = 1).card : ℚ) ≤ 2 * M := by
  classical
  have hsub : S.E.filter (fun t => S.rv t ^ 2 = 1)
      ⊆ (S.E.filter fun t => S.rv t = 1) ∪ (S.E.filter fun t => S.rv t = -1) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htE, hr⟩
    have : (S.rv t - 1) * (S.rv t + 1) = 0 := by nlinarith [hr]
    rcases mul_eq_zero.mp this with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨htE, by linarith⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨htE, by linarith⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (S.E.filter fun t => S.rv t = 1).card
      + (S.E.filter fun t => S.rv t = -1).card ≤ 2 * M := by
    have := T.one; have := T.neg_one; omega
  have : (S.E.filter fun t => S.rv t ^ 2 = 1).card ≤ 2 * M := le_trans h1 h2
  exact_mod_cast this

/-- **Appendix A §4 with `κ > 0` (plan_A §8.2, §8.3(iii)): the two-pole equal-length branch.**

The weight data `A`, `B`, `R`, `D` and the inequalities (1), (2) are *exactly* those of
`EqBA1.Cfg.false_of_weights` — plan_A §8.3(iii) ("风险 4 不成立"): the tables need no retuning.
Only the single strict step of the chain moves: here the `g`-count is an equality and the gain
comes from `κ > 0` at an interior level, which is why `hint` asks for one interior level with
`0 < B a` (plan_A: "表里每个 k 都有内部距离的 `B_a > 0`"). -/
theorem false_of_weights (S : Sys ι k ℓ M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ) (hℓk : ℓ = k)
    (A B R : ℕ → ℚ) (D : ℚ)
    (hA : ∀ b < k, 0 < A b) (hB : ∀ a < k, 0 ≤ B a) (hD : 0 ≤ D)
    (hint : ∃ a, 0 < a ∧ a + 1 < k ∧ 0 < B a)
    (h1 : ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      R a ≤ A b * q + B a * (EqBA1.Cfg.wt k a / (q * EqBA1.Cfg.wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then D else 0))
    (h2 : 2 * D * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (∑ a ∈ range k, R a - ∑ a ∈ range k, B a) - k * ∑ b ∈ range k, A b) :
    False := by
  classical
  subst hℓk
  -- `|rv| = W a / (q · W b)` in squared form
  have hrW : ∀ t ∈ S.E, S.rv t ^ 2 * ((S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t)) ^ 2
      = EqBA1.Cfg.wt ℓ (S.idx t) ^ 2 := by
    intro t ht
    have hi := S.hidx t ht
    have hj := S.hjdx t ht
    have hrv : S.rv t * ((Strict.dP ℓ (S.idx t) : ℚ) * (S.qq t : ℚ))
        = (Strict.dP ℓ (S.jdx t) : ℚ) := by
      rw [rv, div_mul_cancel₀]
      exact mul_ne_zero (Strict.dP_ne_zero hi) (ne_of_gt (S.qq_pos ht))
    have key' : S.rv t ^ 2 * (Strict.dP ℓ (S.idx t) : ℚ) ^ 2 * (S.qq t : ℚ) ^ 2
        = (Strict.dP ℓ (S.jdx t) : ℚ) ^ 2 := by rw [← hrv]; ring
    have e1 := EqBA1.Cfg.dP_sq_choose (k := ℓ) (x := S.idx t) hi
    have e2 := EqBA1.Cfg.dP_sq_choose (k := ℓ) (x := S.jdx t) hj
    have hdi : (Strict.dP ℓ (S.idx t) : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (Strict.dP_ne_zero hi)
    apply mul_left_cancel₀ hdi
    simp only [EqBA1.Cfg.wt] at *
    linear_combination ((((ℓ - 1).choose (S.jdx t) : ℕ) : ℚ)) ^ 2 * key' + e2 - e1
  -- the pointwise inequality
  have hpt : ∀ t ∈ S.E, R (S.idx t) ≤ A (S.jdx t) * (S.qq t : ℚ) + B (S.idx t) * S.rv t ^ 2
      + (if S.rv t ^ 2 = 1 then D else 0) := by
    intro t ht
    have hi := S.hidx t ht
    have hj := S.hjdx t ht
    have hq := S.hq t ht
    have hwb : 0 < EqBA1.Cfg.wt ℓ (S.jdx t) := EqBA1.Cfg.wt_pos hj
    have hqne : ((S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t)) ≠ 0 := by
      have := S.qq_pos ht
      positivity
    have hratio : (EqBA1.Cfg.wt ℓ (S.idx t) / ((S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t))) ^ 2
        = S.rv t ^ 2 := by
      rw [div_pow, eq_comm, eq_div_iff (pow_ne_zero 2 hqne)]
      exact hrW t ht
    have hind : (if (ℓ - 1).choose (S.idx t) = S.qq t * (ℓ - 1).choose (S.jdx t) then D else 0)
        ≤ (if S.rv t ^ 2 = 1 then D else 0) := by
      split_ifs with h1' h2'
      · exact le_refl D
      · exfalso
        apply h2'
        have hw : EqBA1.Cfg.wt ℓ (S.idx t) = (S.qq t : ℚ) * EqBA1.Cfg.wt ℓ (S.jdx t) := by
          rw [EqBA1.Cfg.wt, EqBA1.Cfg.wt, h1']; push_cast; ring
        rw [← hratio, hw, div_self hqne, one_pow]
      · exact hD
      · exact le_refl 0
    have := h1 (S.idx t) hi (S.jdx t) hj (S.qq t) hq
    rw [hratio] at this
    exact this.trans (by linarith [hind])
  have hsum : ∑ t ∈ S.E, R (S.idx t)
      ≤ ∑ t ∈ S.E, (A (S.jdx t) * (S.qq t : ℚ)) + ∑ t ∈ S.E, B (S.idx t) * S.rv t ^ 2
        + ∑ t ∈ S.E, (if S.rv t ^ 2 = 1 then D else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hL : ∑ t ∈ S.E, R (S.idx t) = ∑ a ∈ range ℓ, (M : ℚ) * R a := S.sum_levels R
  -- the `g`-side is an equality here; only `≤` is needed
  have hAsum : ∑ t ∈ S.E, (A (S.jdx t) * (S.qq t : ℚ)) ≤ (N : ℚ) * ∑ b ∈ range ℓ, A b := by
    have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b),
          A (S.jdx t) * (S.qq t : ℚ) = ∑ t ∈ S.E, A (S.jdx t) * (S.qq t : ℚ) :=
      Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
    rw [← hgroup, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb' := mem_range.mp hb
    have he : ∑ t ∈ S.E.filter (fun t => S.jdx t = b), A (S.jdx t) * (S.qq t : ℚ)
        = A b * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
    rw [he, mul_comm (N : ℚ)]
    exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hA b hb').le
  have hBsum := S.sum_levels_sq_lt T hκ B hB hint
  have hDsum : ∑ t ∈ S.E, (if S.rv t ^ 2 = 1 then D else 0) ≤ 2 * M * D := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (S.card_sq_one T) hD
  set SR := ∑ a ∈ range ℓ, R a with hSR
  set SA := ∑ b ∈ range ℓ, A b with hSA
  set SB := ∑ a ∈ range ℓ, B a with hSB
  have eR : ∑ a ∈ range ℓ, (M : ℚ) * R a = M * SR := by rw [hSR, Finset.mul_sum]
  have eB : ∑ a ∈ range ℓ, (M : ℚ) * B a = M * SB := by rw [hSB, Finset.mul_sum]
  rw [eR] at hL
  rw [eB] at hBsum
  have hchain : (M : ℚ) * SR < (N : ℚ) * SA + M * SB + 2 * M * D := by
    rw [← hL]; linarith [hsum, hAsum, hBsum, hDsum]
  have hK : (0 : ℚ) < (ℓ : ℚ) - 1 := S.kQ_sub_one_pos
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast S.hM
  have hdegQ : ((ℓ : ℚ) - 1) * (N : ℚ) = (ℓ : ℚ) * (M : ℚ) := by
    have hc : (((ℓ - 1) * N : ℕ) : ℚ) = ((ℓ * M : ℕ) : ℚ) := by rw [S.hdeg]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_one] at hc
    exact hc
  have e1 : ((ℓ : ℚ) - 1) * ((M : ℚ) * SR) < ((ℓ : ℚ) - 1) * ((N : ℚ) * SA)
      + ((ℓ : ℚ) - 1) * ((M : ℚ) * SB) + ((ℓ : ℚ) - 1) * (2 * (M : ℚ) * D) := by
    nlinarith [hchain, hK]
  have e2 : ((ℓ : ℚ) - 1) * ((N : ℚ) * SA) = (ℓ : ℚ) * (M : ℚ) * SA := by
    rw [← mul_assoc, hdegQ]
  have e3 : (M : ℚ) * (2 * D * ((ℓ : ℚ) - 1))
      ≤ (M : ℚ) * (((ℓ : ℚ) - 1) * (SR - SB) - (ℓ : ℚ) * SA) :=
    mul_le_mul_of_nonneg_left h2 hMpos.le
  rw [e2] at e1
  linarith [e1, e3]

end Sys

end JSP773.EqBA2
