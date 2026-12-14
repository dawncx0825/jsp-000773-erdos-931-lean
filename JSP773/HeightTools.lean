import Mathlib
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.ABC.HeightBounds
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-!
# Height tools for JSP-000773

Upper and lower bounds for the height of a polynomial value, and the
local term of the height at a place.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Arith Polynomial Filter Real

namespace JSP773

variable {K : Type} [Field K] [NumberField K]

/-- The local term of the height of `x` at `v`. -/
def loc (v : Place K) (x : K) : ℝ := log (max (v.abv x) 1)

lemma loc_nonneg (v : Place K) (x : K) : 0 ≤ loc v x := log_nonneg (le_max_right _ _)

lemma mean_loc (x : K) : Gauge.HasMean (fun v : Place K => loc v x) (height x) := by
  simpa only [loc, map_one, div_one] using OAI.NumberTheory.ABC.hasMean_height_div x 1

/-- Upper bound, for any degree bound `n`. -/
lemma poly_upper_aux (n : ℕ) :
    ∀ P : K[X], P.natDegree ≤ n → ∃ C : ℝ, ∀ x, height (P.eval x) ≤ n * height x + C := by
  induction n with
  | zero =>
    intro P hP
    refine ⟨height (P.coeff 0), fun x => ?_⟩
    rw [eq_C_of_natDegree_le_zero hP]
    simp
  | succ n ih =>
    intro P hP
    have hd : P.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    obtain ⟨C, hC⟩ := ih P.divX hd
    refine ⟨log 2 + C + height (P.coeff 0), fun x => ?_⟩
    have e : P.eval x = x * P.divX.eval x + P.coeff 0 := by
      simpa only [eval_mul, eval_X, eval_add, eval_C] using
        (congrArg (Polynomial.eval x) (X_mul_divX_add P)).symm
    rw [e]
    have h1 := height_add_le (x * P.divX.eval x) (P.coeff 0)
    have h2 := height_mul_le x (P.divX.eval x)
    have h3 := hC x
    push_cast
    linarith

lemma poly_upper (P : K[X]) :
    ∃ C : ℝ, ∀ x, height (P.eval x) ≤ P.natDegree * height x + C :=
  poly_upper_aux P.natDegree P le_rfl

/-! ### Lower bound -/

section Lower

variable {F : Type} [Field F]

/-- Triangle inequality: the top term against the rest. -/
lemma abv_eval_ge (w : AbsoluteValue F ℝ) (P : F[X]) (x : F) (hx : 1 ≤ w x) :
    w (P.leadingCoeff) * w x ^ P.natDegree -
      (∑ i ∈ Finset.range P.natDegree, w (P.coeff i)) * w x ^ (P.natDegree - 1) ≤
      w (P.eval x) := by
  set d := P.natDegree
  have hsum : P.eval x = (∑ i ∈ Finset.range d, P.coeff i * x ^ i) + P.leadingCoeff * x ^ d := by
    rw [eval_eq_sum_range, Finset.sum_range_succ]
    rfl
  have hrest : w (∑ i ∈ Finset.range d, P.coeff i * x ^ i) ≤
      (∑ i ∈ Finset.range d, w (P.coeff i)) * w x ^ (d - 1) := by
    refine (w.sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [map_mul, map_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (w.nonneg _)
  have tri : w (P.leadingCoeff * x ^ d) ≤ w (P.eval x) + w (∑ i ∈ Finset.range d, P.coeff i * x ^ i) := by
    have e2 : P.leadingCoeff * x ^ d = P.eval x + -(∑ i ∈ Finset.range d, P.coeff i * x ^ i) := by
      rw [hsum]; ring
    rw [e2]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
  rw [map_mul, map_pow] at tri
  linarith

/-- A local lower bound valid at every absolute value, with a constant
depending only on the absolute values of the coefficients. -/
lemma local_lower_any (w : AbsoluteValue F ℝ) (P : F[X]) (hP : P ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : F,
      P.natDegree * log (max (w x) 1) ≤ log (max (w (P.eval x)) 1) + c := by
  set d := P.natDegree
  set a := w P.leadingCoeff
  have ha : 0 < a := w.pos (leadingCoeff_ne_zero.mpr hP)
  set S := ∑ i ∈ Finset.range d, w (P.coeff i)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => w.nonneg _
  set T := max 1 (2 * S / a)
  have hT : 1 ≤ T := le_max_left _ _
  refine ⟨|log (a / 2)| + d * log T,
    add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hT)), fun x => ?_⟩
  have hl0 : 0 ≤ log (max (w (P.eval x)) 1) := log_nonneg (le_max_right _ _)
  by_cases hx : T ≤ w x
  · have hx1 : 1 ≤ w x := hT.trans hx
    have hlow := abv_eval_ge w P x hx1
    have hpos : 0 < w x := lt_of_lt_of_le one_pos hx1
    -- S * |x|^(d-1) ≤ (a/2) |x|^d
    have hSx : S * w x ^ (d - 1) ≤ a / 2 * w x ^ d := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · have : S = 0 := by simp [S, hd]
        rw [this, zero_mul]; positivity
      · have h2 : 2 * S / a ≤ w x := (le_max_right _ _).trans hx
        have h2' : S ≤ a / 2 * w x := by
          rw [div_le_iff₀ ha] at h2; nlinarith
        calc S * w x ^ (d - 1) ≤ a / 2 * w x * w x ^ (d - 1) :=
              mul_le_mul_of_nonneg_right h2' (by positivity)
          _ = a / 2 * w x ^ d := by
              rw [mul_assoc, ← pow_succ']; congr 2; omega
    have hge : a / 2 * w x ^ d ≤ w (P.eval x) := by nlinarith
    have hgepos : 0 < a / 2 * w x ^ d := by positivity
    have : log (a / 2 * w x ^ d) ≤ log (max (w (P.eval x)) 1) :=
      log_le_log hgepos (hge.trans (le_max_left _ _))
    rw [log_mul (by positivity) (by positivity), log_pow] at this
    rw [max_eq_left hx1]
    have : log (a / 2) ≥ -|log (a / 2)| := neg_abs_le _
    have : 0 ≤ (d : ℝ) * log T := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hT)
    linarith
  · push Not at hx
    have hm : max (w x) 1 ≤ T := max_le hx.le hT
    have hlog : log (max (w x) 1) ≤ log T :=
      log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hm
    have : (d : ℝ) * log (max (w x) 1) ≤ d * log T :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have : 0 ≤ |log (a / 2)| := abs_nonneg _
    linarith

/-- At a nonarchimedean absolute value with integral coefficients, polynomials
of degree `≤ n` grow at most like `|x|^n` for `|x| ≥ 1`. -/
lemma nonarch_eval_le (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) :
    ∀ Q : F[X], Q.natDegree ≤ n → (∀ i, w (Q.coeff i) ≤ 1) →
      ∀ x, 1 ≤ w x → w (Q.eval x) ≤ w x ^ n := by
  induction n with
  | zero =>
    intro Q hQ hc x _
    rw [eq_C_of_natDegree_le_zero hQ, eval_C, pow_zero]
    exact hc 0
  | succ n ih =>
    intro Q hQ hc x hx
    have hd : Q.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have hc' : ∀ i, w (Q.divX.coeff i) ≤ 1 := fun i => by rw [coeff_divX]; exact hc _
    have e : Q.eval x = x * Q.divX.eval x + Q.coeff 0 := by
      simpa only [eval_mul, eval_X, eval_add, eval_C] using
        (congrArg (Polynomial.eval x) (X_mul_divX_add Q)).symm
    rw [e]
    refine (hw _ _).trans (max_le ?_ ?_)
    · rw [map_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih _ hd hc' x hx) (w.nonneg _)
    · exact (hc 0).trans (one_le_pow₀ hx)

/-- At a nonarchimedean absolute value with integral coefficients and a unit
leading coefficient, the local height term is multiplied by the degree. -/
lemma nonarch_lower (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (P : F[X])
    (hc : ∀ i, w (P.coeff i) ≤ 1) (ha : w P.leadingCoeff = 1) (x : F) :
    P.natDegree * log (max (w x) 1) ≤ log (max (w (P.eval x)) 1) := by
  set d := P.natDegree
  by_cases hx : w x ≤ 1
  · rw [max_eq_right hx, log_one, mul_zero]; exact log_nonneg (le_max_right _ _)
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd, Nat.cast_zero, zero_mul]; exact log_nonneg (le_max_right _ _)
  -- P = lead * X^d + Q with deg Q ≤ d - 1
  set Q := P.eraseLead
  have hQd : Q.natDegree ≤ d - 1 := by
    have := eraseLead_natDegree_le P; omega
  have hQc : ∀ i, w (Q.coeff i) ≤ 1 := fun i => by
    rw [eraseLead_coeff]; split
    · simp
    · exact hc i
  have hQx := nonarch_eval_le w hw (d - 1) Q hQd hQc x hx.le
  have hsplit : P.eval x = Q.eval x + P.leadingCoeff * x ^ d := by
    nth_rewrite 1 [← eraseLead_add_C_mul_X_pow P]
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hlt : w (Q.eval x) < w (P.leadingCoeff * x ^ d) := by
    rw [map_mul, ha, one_mul, map_pow]
    calc w (Q.eval x) ≤ w x ^ (d - 1) := hQx
      _ < w x ^ d := pow_lt_pow_right₀ hx (by omega)
  have heq : w (P.eval x) = w x ^ d := by
    rw [hsplit, add_comm, hw.add_eq_left_of_lt (fun a => w.map_neg a) hlt, map_mul, ha, one_mul, map_pow]
  rw [heq, max_eq_left hx.le, max_eq_left (one_le_pow₀ hx.le), log_pow]

end Lower

/-- Lower bound for heights of polynomial values. -/
lemma poly_lower (P : K[X]) :
    ∃ C : ℝ, ∀ x, P.natDegree * height x ≤ height (P.eval x) + C := by
  by_cases hP : P = 0
  · refine ⟨0, fun x => ?_⟩
    simp [hP]
  classical
  choose c hc0 hc using fun v : Place K => local_lower_any v.abv P hP
  let good (v : Place K) : Prop := ¬ v.IsInf ∧ (∀ i, v.abv (P.coeff i) ≤ 1) ∧
    v.abv P.leadingCoeff = 1
  have hgood : ∀ᶠ v in cofinite, good v := by
    have hcoef : ∀ᶠ v : Place K in cofinite, ∀ i ∈ P.support, v.abv (P.coeff i) ≤ 1 :=
      (Filter.eventually_all_finset P.support).mpr fun i _ => Place.eventually_le_one _
    filter_upwards [Place.eventually_not_isInf, hcoef,
      Place.eventually_one (leadingCoeff_ne_zero.mpr hP)] with v h1 h2 h3
    refine ⟨h1, fun i => ?_, h3⟩
    by_cases hi : i ∈ P.support
    · exact h2 i hi
    · rw [notMem_support_iff.mp hi, map_zero]; exact zero_le_one
  let e (v : Place K) : ℝ := if good v then 0 else c v
  have he : Gauge.Light e := by
    rw [Gauge.light_iff_eventually]
    filter_upwards [hgood] with v hv
    exact ite_eq_left hv
  refine ⟨Gauge.mean e, fun x => ?_⟩
  refine ((mean_loc x).const_mul _).le ((mean_loc _).add he.hasMean) (fun v => ?_)
  unfold loc e
  split_ifs with hg
  · rw [add_zero]
    exact nonarch_lower v.abv (Place.isNonarchimedean v hg.1) P hg.2.1 hg.2.2 x
  · exact hc v x

end JSP773
