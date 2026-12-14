import JSP773.DGlobal

/-!
# Appendix D §2: the finite-difference operators

Peilin Liu's (7) is stated for the grid `X_i = 2i - A`; this development uses the grid
`X_i = i` of `JSP773.lev`, so the step is `1` instead of `2` and the two operators read

```
Δ_X R = (X - A)^h (X + 1)^w R(X + 1, Y, T (X - A)/(X + 1))   - X^(w+h) R,
Δ_Y R = (Y - B)^(w+h)   R(X, Y + 1, T (Y + 1)/(Y - B))       - Y^(w+h) R,
```

with `A = k - 1` and `B = ℓ - 1` the last levels. Writing `R = ∑ c_{abr} X^a Y^b T^r` with
`T`-degree at most `w` and clearing the `T`-denominator turns these into

```
Δ_X R = ∑ c_{abr} ((X - A)^(h+r) (X + 1)^(w-r+a) - X^(w+h+a)) Y^b T^r,
Δ_Y R = ∑ c_{abr} ((Y - B)^(w+h-r) (Y + 1)^(r+b) - Y^(w+h+b)) X^a T^r,
```

so each operator acts on a monomial through a one-variable kernel. Both summands are monic of
degree `w + h + a` (resp. `w + h + b`), so the top coefficients cancel and the exponent rises by
exactly `c = w + h - 1`. The coefficient at that exponent is

```
α + w - h A    with α = a - k r,        resp.   β - (w+h) B   with β = b + ℓ r,
```

affine in `α` (resp. `β`) with slope one and an additive constant shared by all monomials. Hence
iterating `i` times multiplies a surviving coefficient by a polynomial of degree `i` in `α`, whose
linear factors increase by `c` at each step; `JSP773.DVander` turns that triangularity into the
two consequences used in §§3.1–3.2.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### The `X` direction -/

/-- The monic factor `(X - A)^(h+r) (X + 1)^(w-r+a)` of the translated summand. -/
def xfac (A w h a r : ℕ) : 𝕜[X] :=
  (X - C (A : 𝕜)) ^ (h + r) * (X + C (1 : 𝕜)) ^ (w - r + a)

lemma xfac_monic (A w h a r : ℕ) : (xfac (𝕜 := 𝕜) A w h a r).Monic :=
  (((monic_X_sub_C _).pow _).mul ((monic_X_add_C _).pow _))

lemma xfac_natDegree {A w h a r : ℕ} (hr : r ≤ w) :
    (xfac (𝕜 := 𝕜) A w h a r).natDegree = w + h + a := by
  have h1 : ((X - C (A : 𝕜)) ^ (h + r)).natDegree = h + r := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h2 : ((X + C (1 : 𝕜)) ^ (w - r + a)).natDegree = w - r + a := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  rw [xfac, ((monic_X_sub_C _).pow _).natDegree_mul ((monic_X_add_C _).pow _), h1, h2]
  omega

lemma xfac_nextCoeff (A w h a r : ℕ) :
    (xfac (𝕜 := 𝕜) A w h a r).nextCoeff =
      (h + r) • (-(A : 𝕜)) + (w - r + a) • (1 : 𝕜) := by
  rw [xfac, ((monic_X_sub_C _).pow _).nextCoeff_mul ((monic_X_add_C _).pow _),
    (monic_X_sub_C _).nextCoeff_pow, (monic_X_add_C _).nextCoeff_pow,
    nextCoeff_X_sub_C, nextCoeff_X_add_C]

/-- The `X`-direction kernel: the coefficient of `X^(a')` in `Δ_X` of the monomial `(a, r)`. -/
def kX (A w h a r a' : ℕ) : 𝕜 := (xfac A w h a r - X ^ (w + h + a)).coeff a'

lemma kX_eq_zero_of_gt {A w h a r a' : ℕ} (hr : r ≤ w) (ha' : w + h + a < a') :
    kX (𝕜 := 𝕜) A w h a r a' = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ ha')
  refine (natDegree_sub_le _ _).trans ?_
  rw [xfac_natDegree hr, natDegree_X_pow]
  simp

/-- The top coefficients cancel. -/
lemma kX_top {A w h a r : ℕ} (hr : r ≤ w) : kX (𝕜 := 𝕜) A w h a r (w + h + a) = 0 := by
  have h1 : (xfac (𝕜 := 𝕜) A w h a r).coeff (w + h + a) = 1 := by
    have := xfac_monic (𝕜 := 𝕜) A w h a r
    rw [← xfac_natDegree (𝕜 := 𝕜) (A := A) (h := h) (a := a) hr]
    exact this
  rw [kX, coeff_sub, h1, coeff_X_pow, if_pos rfl, sub_self]

/-- **The coefficient at the raised exponent.** With `c = w + h - 1` the exponent rises by `c`,
and the coefficient there is `α + w - h A`, affine in `α = a - k r` with `k = A + 1`. -/
theorem kX_next {A w h a r : ℕ} (hr : r ≤ w) (hpos : 1 ≤ w + h + a) :
    kX (𝕜 := 𝕜) A w h a r (w + h + a - 1) =
      ((a : 𝕜) - ((A : 𝕜) + 1) * r) + ((w : 𝕜) - h * A) := by
  have hm := xfac_monic (𝕜 := 𝕜) A w h a r
  have hd := xfac_natDegree (𝕜 := 𝕜) (A := A) (w := w) (h := h) (a := a) (r := r) hr
  have h1 : (xfac (𝕜 := 𝕜) A w h a r).coeff (w + h + a - 1) =
      (xfac (𝕜 := 𝕜) A w h a r).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega), hd]
  have h2 : ((X : 𝕜[X]) ^ (w + h + a)).coeff (w + h + a - 1) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  rw [kX, coeff_sub, h1, h2, xfac_nextCoeff, sub_zero]
  rw [nsmul_eq_mul, nsmul_eq_mul, show w - r + a = (w + a) - r by omega,
    Nat.cast_sub (by omega : r ≤ w + a)]
  push_cast
  ring

/-! ### The `Y` direction -/

/-- The monic factor `(Y - B)^(w+h-r) (Y + 1)^(r+b)` of the translated summand. -/
def yfac (B w h b r : ℕ) : 𝕜[X] :=
  (X - C (B : 𝕜)) ^ (w + h - r) * (X + C (1 : 𝕜)) ^ (r + b)

lemma yfac_monic (B w h b r : ℕ) : (yfac (𝕜 := 𝕜) B w h b r).Monic :=
  (((monic_X_sub_C _).pow _).mul ((monic_X_add_C _).pow _))

lemma yfac_natDegree {B w h b r : ℕ} (hr : r ≤ w + h) :
    (yfac (𝕜 := 𝕜) B w h b r).natDegree = w + h + b := by
  have h1 : ((X - C (B : 𝕜)) ^ (w + h - r)).natDegree = w + h - r := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h2 : ((X + C (1 : 𝕜)) ^ (r + b)).natDegree = r + b := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  rw [yfac, ((monic_X_sub_C _).pow _).natDegree_mul ((monic_X_add_C _).pow _), h1, h2]
  omega

lemma yfac_nextCoeff (B w h b r : ℕ) :
    (yfac (𝕜 := 𝕜) B w h b r).nextCoeff =
      (w + h - r) • (-(B : 𝕜)) + (r + b) • (1 : 𝕜) := by
  rw [yfac, ((monic_X_sub_C _).pow _).nextCoeff_mul ((monic_X_add_C _).pow _),
    (monic_X_sub_C _).nextCoeff_pow, (monic_X_add_C _).nextCoeff_pow,
    nextCoeff_X_sub_C, nextCoeff_X_add_C]

/-- The `Y`-direction kernel. -/
def kY (B w h b r b' : ℕ) : 𝕜 := (yfac B w h b r - X ^ (w + h + b)).coeff b'

lemma kY_eq_zero_of_gt {B w h b r b' : ℕ} (hr : r ≤ w + h) (hb' : w + h + b < b') :
    kY (𝕜 := 𝕜) B w h b r b' = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hb')
  refine (natDegree_sub_le _ _).trans ?_
  rw [yfac_natDegree hr, natDegree_X_pow]
  simp

lemma kY_top {B w h b r : ℕ} (hr : r ≤ w + h) : kY (𝕜 := 𝕜) B w h b r (w + h + b) = 0 := by
  have h1 : (yfac (𝕜 := 𝕜) B w h b r).coeff (w + h + b) = 1 := by
    have := yfac_monic (𝕜 := 𝕜) B w h b r
    rw [← yfac_natDegree (𝕜 := 𝕜) (B := B) (h := h) (b := b) hr]
    exact this
  rw [kY, coeff_sub, h1, coeff_X_pow, if_pos rfl, sub_self]

/-- **The coefficient at the raised exponent, `Y` direction**: `β - (w+h) B` with `β = b + ℓ r`
and `ℓ = B + 1`. -/
theorem kY_next {B w h b r : ℕ} (hr : r ≤ w + h) (hpos : 1 ≤ w + h + b) :
    kY (𝕜 := 𝕜) B w h b r (w + h + b - 1) =
      ((b : 𝕜) + ((B : 𝕜) + 1) * r) - ((w : 𝕜) + h) * B := by
  have hm := yfac_monic (𝕜 := 𝕜) B w h b r
  have hd := yfac_natDegree (𝕜 := 𝕜) (B := B) (w := w) (h := h) (b := b) (r := r) hr
  have h1 : (yfac (𝕜 := 𝕜) B w h b r).coeff (w + h + b - 1) =
      (yfac (𝕜 := 𝕜) B w h b r).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega), hd]
  have h2 : ((X : 𝕜[X]) ^ (w + h + b)).coeff (w + h + b - 1) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  rw [kY, coeff_sub, h1, h2, yfac_nextCoeff, sub_zero]
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hr]
  push_cast
  ring

end JSP773.DSec1
