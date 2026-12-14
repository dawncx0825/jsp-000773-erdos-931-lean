import JSP773.TriC7Coord
import JSP773.TriC9Chk

/-!
# The grid, the coordinate and the range cover, parameterised over `(k, ℓ)`

`JSP773/TriC7Coord.lean` and `JSP773/TriC7Excl.lean` fix `k = ℓ = 3` in three places: the
marked-value product `∏_{i=1}^{3}`, the coordinate `f = F + 2`, and the per-range certificate
choice inside the slope window `(1, 3/2)`.  This file replaces each by the parameterised form, with
the `(3, 3)` objects recovered as instances.

**Naming.**  The `x`, `y` of the general parameter tuple `(k, ℓ, w, o, x, y, s, t₀)` are *not*
coordinate shifts: in `src/data/verify_small.py` they are the arguments of `marks(k, x, s)`, i.e.
the exponent an **outer** level carries, which is `Cert.A` resp. `Cert.B` here — already a field of
`JSP773.TriC0.Cert`.  The coordinate is a separate datum, written `(σ, sh)` below for
`f = σ·F + sh`; Appendix C uses `(1, 2)` (grid `{1, 0, −1}`) and the manuscript's main text uses
`(2, k+1)` (grid `{k−1, k−3, …, 1−k}`, i.e. `−gridV k i`, `gridNum_scale_two`).

* `gridNum k σ sh f`, `IsMarkG k σ sh f τ` — the marked-value product of a `k`-point grid read in
  the coordinate `f = σF + sh`, and the marked points it defines.  `gridNum_one_two` /
  `isMarkG_one_two` give `f (f² − 1)` and `JSP773.TriC2.IsMarkC` at `(k, σ, sh) = (3, 1, 2)`.
* `coordP σ sh F = σF + sh`, `coordL σ sh m F = σF/t^m + sh` — the two coordinates, with
  `coordP_one_two` / `coordL_one_two` recovering `JSP773.TriC7.triP` / `triL`.
* `isMarkG_coordP`, `isMarkG_coordL` — the marked points of those coordinates are the zeros of
  `∏_{i=1}^{k} (F + i)` resp. `∏_{i=1}^{k} (F + i t^m)`, i.e. the `matching` field of
  `OnePoleData k ℓ` / `TwoPoleData k ℓ` verbatim, **for every `k` and every `(σ, sh)` with
  `σ ≠ 0`**.  `JSP773.TriC7.isMarkC_triP` / `isMarkC_triL` are the `(3, 1, 2)` case.
* the `k = 3` bridges of the level data of `JSP773/TriC9Chk.lean` (`gridR_three_*`, `rowIG_three`,
  …), which pin down how a `k`-point level list degenerates to the `Bool` of
  `JSP773.TriC2.markR` and to `JSP773.TriC3.rowI` / `rowJ`.

**What this file does not do, and cannot:** the chain `ell → jet → markVal → Pi → specCoef` (and
hence `JSP773.TriC2.Jval`, `JSP773.TriC0.facTab`, `blockOK*` and `JSP773.TriC4.marks_low`) is tied
to the two-level `Bool` of the three-point grid and to rows carrying `f^{2a}`.  Replacing
`IsMarkC` by `IsMarkG` there changes `marks_low`'s statement, which is frozen; see the report.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC9

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## The `k = 3` bridges of the level data -/

lemma gridV_three_zero : gridV 3 0 = -2 := by decide
lemma gridV_three_one : gridV 3 1 = 0 := by decide
lemma gridV_three_two : gridV 3 2 = 2 := by decide

/-- The level constants of the three-point grid are `1, −2, 1`: the two values of
`JSP773.TriC2.markR`, the middle one being the centre level. -/
lemma gridR_three_zero : gridR 3 0 = markR false := by decide
lemma gridR_three_one : gridR 3 1 = markR true := by decide
lemma gridR_three_two : gridR 3 2 = markR false := by decide

lemma gridE_three_outer_lo (sB aB : ℕ) : gridE sB aB 3 0 = aB := by
  norm_num [gridE, gridV]
lemma gridE_three_centre (sB aB : ℕ) : gridE sB aB 3 1 = sB := by
  norm_num [gridE, gridV]
lemma gridE_three_outer_hi (sB aB : ℕ) : gridE sB aB 3 2 = aB := by
  norm_num [gridE, gridV]

lemma preLev_three (sB aB : ℕ) : preLev sB aB 3 = 2 * (aB : ℤ) + (sB : ℤ) := by
  norm_num [preLev]

/-- **Degeneration of the row exponents.**  A `(3, 3)` certificate row carries `f^{2a}`, the general
format carries `f^a`; with that substitution `rowIG` is `JSP773.TriC3.rowI`.  The `2 *` is the
coordinate rescaling `σ = 1` against `σ = 2`, and is exactly why a `(3, 3)` certificate is **not** a
general-format certificate with the same integers. -/
lemma rowIG_three (c : Cert) (u a : ℕ) : rowIG c 3 u (2 * a) = rowI c u a := by
  rw [rowIG, rowI, preLev_three]
  push_cast
  ring

lemma rowJG_three (c : Cert) (v b : ℕ) : rowJG c 3 v (2 * b) = rowJ c v b := by
  rw [rowJG, rowJ, preLev_three]
  push_cast
  ring

/-! ## The general grid product -/

/-- **The marked-value product of a `k`-point grid, in the coordinate `f = σ·F + sh`.**  The zeros
of `∏_{i=1}^{k}(F + i)` sit at `f = sh − σ i`, so the marked points of `f` are the zeros of
`∏_{i=1}^{k} (f + (σ i − sh))`. -/
def gridNum (k : ℕ) (σ sh : ℤ) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ∏ i ∈ Finset.Icc (1 : ℕ) k, (f + (((σ * (i : ℤ) - sh : ℤ)) : RatFunc 𝕜))

/-- `∏_{i=1}^{k} (F + i)`: the `matching` field of `OnePoleData k ℓ` (`numPoly k 0 0 F`). -/
def gridPoly (k : ℕ) (F : 𝕜[X]) : 𝕜[X] :=
  ∏ i ∈ Finset.Icc (1 : ℕ) k, (F + Polynomial.C ((i : ℕ) : 𝕜))

/-- `∏_{i=1}^{k} (F + i t^m)`: the `matching` field of `TwoPoleData k ℓ`. -/
def gridPolyL (k m : ℕ) (F : 𝕜[X]) : 𝕜[X] :=
  ∏ i ∈ Finset.Icc (1 : ℕ) k, (F + Polynomial.C ((i : ℕ) : 𝕜) * X ^ m)

/-- `τ` is a **marked point** of `f` for the `k`-point grid read in the coordinate `σ·F + sh`. -/
def IsMarkG (k : ℕ) (σ sh : ℤ) (f : RatFunc 𝕜) (τ : 𝕜) : Prop :=
  0 < RF.ordAt τ (gridNum k σ sh f)

/-- **Degeneration.**  `(k, σ, sh) = (3, 1, 2)` is the Appendix C grid `{1, 0, −1}`, whose product
is `f (f² − 1)`. -/
lemma gridNum_one_two (f : RatFunc 𝕜) : gridNum 3 1 2 f = f * (f ^ 2 - 1) := by
  rw [gridNum, show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} from by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  push_cast
  ring

/-- **Degeneration.**  `IsMarkG 3 1 2` is `JSP773.TriC2.IsMarkC`. -/
lemma isMarkG_one_two (f : RatFunc 𝕜) (τ : 𝕜) : IsMarkG 3 1 2 f τ ↔ IsMarkC f τ := by
  rw [IsMarkG, IsMarkC, gridNum_one_two]

/-- **The `σ = 2` family is the centred grid of `JSP773.TriC9.gridV`**: in the manuscript's own
coordinate `f = 2F + k + 1` the `k` grid values are `−gridV k 0, …, −gridV k (k−1)`, which is the
level list the general format's `marks(k, x, s)` enumerates. -/
lemma gridNum_scale_two (k : ℕ) (f : RatFunc 𝕜) :
    gridNum k 2 ((k : ℤ) + 1) f
      = ∏ i ∈ Finset.Icc (1 : ℕ) k, (f + (((gridV k (i - 1)) : ℤ) : RatFunc 𝕜)) := by
  rw [gridNum]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have hv : (2 * (i : ℤ) - ((k : ℤ) + 1)) = gridV k (i - 1) := by
    rw [gridV]
    have h1 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    rw [h1]
    ring
  rw [hv]

/-! ## The general coordinates -/

/-- **The general one-pole coordinate** `f = σ·F + sh`; `JSP773.TriC7.triP` is `(σ, sh) = (1, 2)`. -/
def coordP (σ sh : ℤ) (F : 𝕜[X]) : RatFunc 𝕜 :=
  RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) * F + Polynomial.C ((sh : ℤ) : 𝕜))

/-- **The general two-pole (Laurent) coordinate** `f = σ·F/t^m + sh`; `JSP773.TriC7.triL` is
`(σ, sh) = (1, 2)`. -/
def coordL (σ sh : ℤ) (m : ℕ) (F : 𝕜[X]) : RatFunc 𝕜 :=
  RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) * F + Polynomial.C ((sh : ℤ) : 𝕜) * X ^ m)
    / RF.ofPoly (X ^ m : 𝕜[X])

lemma coordP_one_two (F : 𝕜[X]) : coordP 1 2 F = JSP773.TriC7.triP F := by
  rw [coordP, JSP773.TriC7.triP]
  norm_num

lemma coordL_one_two (m : ℕ) (F : 𝕜[X]) : coordL 1 2 m F = JSP773.TriC7.triL m F := by
  rw [coordL, JSP773.TriC7.triL]
  norm_num

/-! ## The marked points of the general coordinates -/

private lemma add_C_ne_zero' {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (a : 𝕜) :
    F + Polynomial.C a ≠ 0 := by
  intro hc
  have h := natDegree_add_C (p := F) (a := a)
  rw [hc, natDegree_zero] at h
  omega

private lemma lauN_ne_zero' {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) (a : 𝕜) :
    F + Polynomial.C a * X ^ m ≠ 0 := by
  intro hc
  refine hF0 ?_
  have h := congrArg (fun p => Polynomial.eval 0 p) hc
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
    zero_pow (by omega : m ≠ 0), mul_zero, add_zero] at h
  exact h

lemma gridPoly_ne_zero {k : ℕ} {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) : gridPoly k F ≠ 0 := by
  rw [gridPoly]
  exact Finset.prod_ne_zero_iff.2 fun i _ => add_C_ne_zero' hF _

lemma gridPolyL_ne_zero {k m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) :
    gridPolyL k m F ≠ 0 := by
  rw [gridPolyL]
  exact Finset.prod_ne_zero_iff.2 fun i _ => lauN_ne_zero' hm hF0 _

private lemma intCast_ofPoly (z : ℤ) :
    ((z : ℤ) : RatFunc 𝕜) = RF.ofPoly ((z : ℤ) : 𝕜[X]) :=
  (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) z).symm

lemma gridNum_coordP (k : ℕ) (σ sh : ℤ) (F : 𝕜[X]) :
    gridNum k σ sh (coordP σ sh F)
      = RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F) := by
  have hfac : (∏ i ∈ Finset.Icc (1 : ℕ) k,
        (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜))))
      = Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F := by
    rw [gridPoly, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  rw [gridNum, ← hfac]
  show _ = algebraMap 𝕜[X] (RatFunc 𝕜) (∏ i ∈ Finset.Icc (1 : ℕ) k,
      (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜))))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coordP, intCast_ofPoly]
  show algebraMap 𝕜[X] (RatFunc 𝕜) _ + algebraMap 𝕜[X] (RatFunc 𝕜) _
      = algebraMap 𝕜[X] (RatFunc 𝕜) _
  rw [← map_add]
  congr 1
  rw [show (Polynomial.C ((σ : ℤ) : 𝕜)) = ((σ : ℤ) : 𝕜[X]) from map_intCast Polynomial.C σ,
    show (Polynomial.C ((sh : ℤ) : 𝕜)) = ((sh : ℤ) : 𝕜[X]) from map_intCast Polynomial.C sh,
    show (Polynomial.C (((i : ℕ)) : 𝕜)) = ((i : ℕ) : 𝕜[X]) from map_natCast Polynomial.C i]
  push_cast
  ring

/-- **The marked points of `f = σF + sh`** are the zeros of `∏_{i=1}^{k}(F + i)`: the `matching`
field of `OnePoleData k ℓ`, for every `k` and every coordinate with `σ ≠ 0`.
`(k, σ, sh) = (3, 1, 2)` is `JSP773.TriC7.isMarkC_triP`. -/
theorem isMarkG_coordP {k : ℕ} {σ sh : ℤ} (hσ : σ ≠ 0) {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (τ : 𝕜) :
    IsMarkG k σ sh (coordP σ sh F) τ
      ↔ (∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜))) = 0 := by
  have hσk : ((σ : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hσ
  have hQ : Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.2 hσk)) (gridPoly_ne_zero hF)
  have hev : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F).eval τ
      = ((σ : ℤ) : 𝕜) ^ k * ∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜)) := by
    rw [eval_mul, eval_pow, eval_C, gridPoly, eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp
  rw [IsMarkG, gridNum_coordP, RF.ordAt_ofPoly τ hQ]
  constructor
  · intro h
    have h1 : 0 < (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F).rootMultiplicity τ := by
      exact_mod_cast h
    have h2 := (rootMultiplicity_pos hQ).1 h1
    rw [IsRoot, hev] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hσk)
  · intro h
    have h2 : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F).IsRoot τ := by
      rw [IsRoot, hev, h, mul_zero]
    exact_mod_cast (rootMultiplicity_pos hQ).2 h2

lemma gridNum_coordL (k : ℕ) (σ sh : ℤ) (m : ℕ) (F : 𝕜[X]) :
    gridNum k σ sh (coordL σ sh m F)
      = RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F)
          / (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ^ k := by
  have hD : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero m X_ne_zero)
  have hcard : ((RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜)) ^ k
      = ∏ _i ∈ Finset.Icc (1 : ℕ) k, (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) := by
    simp [Finset.prod_const, Nat.card_Icc]
  have hfac : (∏ i ∈ Finset.Icc (1 : ℕ) k,
        (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜) * X ^ m)))
      = Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F := by
    rw [gridPolyL, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  rw [gridNum, ← hfac]
  show _ = algebraMap 𝕜[X] (RatFunc 𝕜) (∏ i ∈ Finset.Icc (1 : ℕ) k,
      (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜) * X ^ m)))
      / (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ^ k
  rw [map_prod, hcard, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eq_div_iff hD, coordL, add_mul, div_mul_cancel₀ _ hD, intCast_ofPoly]
  show algebraMap 𝕜[X] (RatFunc 𝕜) _
      + algebraMap 𝕜[X] (RatFunc 𝕜) _ * algebraMap 𝕜[X] (RatFunc 𝕜) _
      = algebraMap 𝕜[X] (RatFunc 𝕜) _
  rw [← map_mul, ← map_add]
  congr 1
  rw [show (Polynomial.C ((σ : ℤ) : 𝕜)) = ((σ : ℤ) : 𝕜[X]) from map_intCast Polynomial.C σ,
    show (Polynomial.C ((sh : ℤ) : 𝕜)) = ((sh : ℤ) : 𝕜[X]) from map_intCast Polynomial.C sh,
    show (Polynomial.C (((i : ℕ)) : 𝕜)) = ((i : ℕ) : 𝕜[X]) from map_natCast Polynomial.C i]
  push_cast
  ring

/-- **The marked points of `f = σF/t^m + sh`** away from the pole are the zeros of
`∏_{i=1}^{k}(F + i t^m)`: the `matching` field of `TwoPoleData k ℓ`, for every `k` and every
coordinate with `σ ≠ 0`.  `(k, σ, sh) = (3, 1, 2)` is `JSP773.TriC7.isMarkC_triL`. -/
theorem isMarkG_coordL {k m : ℕ} (hm : 1 ≤ m) {σ sh : ℤ} (hσ : σ ≠ 0) {F : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) {τ : 𝕜} (hτ : τ ≠ 0) :
    IsMarkG k σ sh (coordL σ sh m F) τ
      ↔ (∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 := by
  have hσk : ((σ : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hσ
  have hXm : (X ^ m : 𝕜[X]) ≠ 0 := pow_ne_zero m X_ne_zero
  have hQ : Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.2 hσk)) (gridPolyL_ne_zero hm hF0)
  have hDk : ((X ^ m : 𝕜[X]) ^ k) ≠ 0 := pow_ne_zero k hXm
  have hpow : ((RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜)) ^ k
      = RF.ofPoly ((X ^ m : 𝕜[X]) ^ k) := by
    show _ = algebraMap 𝕜[X] (RatFunc 𝕜) _
    rw [map_pow]
  have hrm : ((X ^ m : 𝕜[X]) ^ k).rootMultiplicity τ = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, hτ])
  have hev : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F).eval τ
      = ((σ : ℤ) : 𝕜) ^ k * ∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜) * τ ^ m) := by
    rw [eval_mul, eval_pow, eval_C, gridPolyL, eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp
  rw [IsMarkG, gridNum_coordL, hpow, RF.ordAt_div_poly τ hQ hDk, hrm, Nat.cast_zero, sub_zero]
  constructor
  · intro h
    have h1 : 0 < (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F).rootMultiplicity τ := by
      exact_mod_cast h
    have h2 := (rootMultiplicity_pos hQ).1 h1
    rw [IsRoot, hev] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hσk)
  · intro h
    have h2 : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F).IsRoot τ := by
      rw [IsRoot, hev, h, mul_zero]
    exact_mod_cast (rootMultiplicity_pos hQ).2 h2

#print axioms isMarkG_one_two
#print axioms isMarkG_coordP
#print axioms isMarkG_coordL
#print axioms gridNum_scale_two
#print axioms rowIG_three

end JSP773.TriC9

end
