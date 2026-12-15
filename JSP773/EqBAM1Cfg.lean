import JSP773.StrictBound

/-!
# Appendix A milestone M1 (equal lengths, one pole): the abstract configuration

Appendix A §§1–5 prove the strict degree bound `(ℓ-1) deg g < k deg f` by contradiction from an
*extremal configuration*.  For `ℓ < k` the cloud file `JSP773/StrictBound.lean` already carries the
whole argument; only its very last arithmetic step (`Strict.final_arith`, which needs `k - ℓ ≥ 1`)
fails at `ℓ = k`.  Appendix A §§3–4 replace that step by a *weighted* count, and the weights depend
on `k`.

This file isolates the data that the weighted counts consume, so that the three branches of A §§3–4
(`k = 3`, `4 ≤ k ≤ 12`, `k ≥ 13`) can be written against one interface.

`Cfg ι k m n` records, for the extremal configuration of two polynomials of degrees `m`, `n`:

* a finite set `E` of marked points (the common marked set, minus the one unmatched point);
* the level indices `idx t < k` of `f` and `jdx t < k` of `g` at `t`;
* the local degree `qq t ≥ 1` of `g` at `t`;
* the rational value `r t` of the differential quotient `H` of A §1 at `t`.

The fields are exactly the five facts A §§1–5 establish: every `f`-level carries `m` simple points
(`hlevel`); every `g`-level carries `n` points with multiplicity, and `E` misses at least one of
them (`hglt`); the fibre sums of `r²` are at most `m` (`hsq`) and discretely convex (`hconv`); the
fibre sums of `r` are affine (`haff`); `H ∓ 1` have at most `m` roots (`hone`, `honeg`); and the
local computation of A §1, `H(t) = dP k j / (q · dP k i)` (`hr`).
-/

noncomputable section

namespace JSP773.EqBA1

open Polynomial Finset

variable {ι : Type*}

/-- The data of an extremal configuration for equal lengths (Appendix A §§1–5). -/
structure Cfg (ι : Type*) (k m n : ℕ) where
  /-- The marked set of `f`. -/
  E : Finset ι
  /-- The `f`-level of a marked point. -/
  idx : ι → ℕ
  /-- The `g`-level of a marked point. -/
  jdx : ι → ℕ
  /-- The local degree of `g` at a marked point. -/
  qq : ι → ℕ
  /-- The value of the differential quotient `H` of A §1, a rational number. -/
  r : ι → ℚ
  hk : 3 ≤ k
  hm : 1 ≤ m
  /-- The extremal degree relation. -/
  hdeg : (k - 1) * n = k * m
  hq : ∀ t ∈ E, 1 ≤ qq t
  hidx : ∀ t ∈ E, idx t < k
  hjdx : ∀ t ∈ E, jdx t < k
  /-- Every `f`-level carries exactly `m` marked points (`f` is unramified on `E`). -/
  hlevel : ∀ a < k, (E.filter fun t => idx t = a).card = m
  /-- Every `g`-level carries `n` points counted with the local degree, and `E` misses one point. -/
  hglt : ∀ w : ℕ → ℚ, (∀ b < k, 0 < w b) →
      ∑ t ∈ E, w (jdx t) * (qq t : ℚ) < n * ∑ b ∈ range k, w b
  /-- `M₂(i) ≤ 1` after normalisation. -/
  hsq : ∀ a < k, ∑ t ∈ E.filter (fun t => idx t = a), r t ^ 2 ≤ (m : ℚ)
  /-- `M₂` is discretely convex. -/
  hconv : ∀ a < k, ((k : ℚ) - 1) * ∑ t ∈ E.filter (fun t => idx t = a), r t ^ 2
      ≤ ((k : ℚ) - 1 - a) * ∑ t ∈ E.filter (fun t => idx t = 0), r t ^ 2
        + a * ∑ t ∈ E.filter (fun t => idx t = k - 1), r t ^ 2
  /-- `M₁` is affine. -/
  haff : ∀ a < k, ∑ t ∈ E.filter (fun t => idx t = a), r t
      = ∑ t ∈ E.filter (fun t => idx t = 0), r t
        + a * (∑ t ∈ E.filter (fun t => idx t = 1), r t
          - ∑ t ∈ E.filter (fun t => idx t = 0), r t)
  /-- `H = 1` at no more than `m` marked points. -/
  hone : (E.filter fun t => r t = 1).card ≤ m
  /-- `H = -1` at no more than `m` marked points. -/
  honeg : (E.filter fun t => r t = -1).card ≤ m
  /-- The local value of A §1. -/
  hr : ∀ t ∈ E, r t * ((Strict.dP k (idx t) : ℚ) * (qq t : ℚ)) = (Strict.dP k (jdx t) : ℚ)

namespace Cfg

/-- `|dP k x| · C(k-1, x) = (k-1)!`, in squared form so that no absolute value is needed. -/
lemma dP_sq_choose {k x : ℕ} (hx : x < k) :
    (Strict.dP k x : ℚ) ^ 2 * (((k - 1).choose x : ℕ) : ℚ) ^ 2
      = (((k - 1).factorial : ℕ) : ℚ) ^ 2 := by
  have hxle : x ≤ k - 1 := by omega
  have habs := Strict.abs_dP hx
  have hsq : (Strict.dP k x : ℚ) ^ 2 = ((x.factorial : ℚ) * ((k - 1 - x).factorial : ℚ)) ^ 2 := by
    rw [← sq_abs, habs]
  have hch : ((k - 1).choose x) * x.factorial * (k - 1 - x).factorial = (k - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial hxle
  have hchQ : (((k - 1).choose x : ℕ) : ℚ) * (x.factorial : ℚ) * ((k - 1 - x).factorial : ℚ)
      = (((k - 1).factorial : ℕ) : ℚ) := by exact_mod_cast congrArg (fun z : ℕ => (z : ℚ)) hch
  rw [hsq, ← mul_pow, ← hchQ]
  ring

variable {k m n : ℕ}

/-- The absolute value of `r` in binomial form: `|r| = W_i / (q · W_j)` with `W_a = C(k-1, a)`,
stated after squaring. -/
lemma rW (C : Cfg ι k m n) {t : ι} (ht : t ∈ C.E) :
    C.r t ^ 2 * ((C.qq t : ℚ) * (((k - 1).choose (C.jdx t) : ℕ) : ℚ)) ^ 2
      = ((((k - 1).choose (C.idx t) : ℕ) : ℚ)) ^ 2 := by
  have hi := C.hidx t ht
  have hj := C.hjdx t ht
  have key : (C.r t * ((Strict.dP k (C.idx t) : ℚ) * (C.qq t : ℚ))) ^ 2
      = (Strict.dP k (C.jdx t) : ℚ) ^ 2 := by rw [C.hr t ht]
  have key' : C.r t ^ 2 * (Strict.dP k (C.idx t) : ℚ) ^ 2 * (C.qq t : ℚ) ^ 2
      = (Strict.dP k (C.jdx t) : ℚ) ^ 2 := by rw [← key]; ring
  have e1 := dP_sq_choose (k := k) (x := C.idx t) hi
  have e2 := dP_sq_choose (k := k) (x := C.jdx t) hj
  have hdi : (Strict.dP k (C.idx t) : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (Strict.dP_ne_zero hi)
  apply mul_left_cancel₀ hdi
  linear_combination ((((k - 1).choose (C.jdx t) : ℕ) : ℚ)) ^ 2 * key' + e2 - e1

end Cfg

end JSP773.EqBA1
