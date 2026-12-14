import JSP773.DGlobal

/-!
# Slack under the two operators of (7)

The Laurent case needs regularity at `t = 0` as well as at `t = ∞`, i.e. **every** monomial of the
relation must have slack `≥ 0` (`X_pow_dvd_PhiH`), not just the top one. The manuscript gets this
from the iteration bound: *"Suppose a nonzero relation satisfying (3) has least slack `D > 0`. For
all `i, j ≥ 0` with `c(i + ρ j) < D`, apply the two operators `i, j` times. All new slacks are
positive."* (Unequal-lengths.md, §2.)

The reason is that `slack` is affine in the two exponents: the `X` operator shifts `a ↦ a + c` and
the `Y` operator shifts `b ↦ b + c` (`c = w + h - 1`, `DCons1`), and

`slack (a + c, b, r) = slack (a, b, r) - m c`,  `slack (a, b + c, r) = slack (a, b, r) - n c`,

so after `i` and `j` applications the slack has dropped by exactly `c (m i + n j)`, which is
`m · c (i + ρ j)` with `ρ = n / m`. Note `slack` itself is shared by the one-pole and the two-pole
case (there `m, n` are the degrees of `f, g`, here the pole orders), so these lemmas serve both.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- The `X` operator shifts `a` by `c` and drops the slack by `m c`. -/
lemma slack_add_fst (k ℓ m n w x y a b r c : ℕ) :
    slack k ℓ m n w x y (a + c, b, r) = slack k ℓ m n w x y (a, b, r) - m * c := by
  simp only [slack]
  push_cast
  ring

/-- The `Y` operator shifts `b` by `c` and drops the slack by `n c`. -/
lemma slack_add_snd (k ℓ m n w x y a b r c : ℕ) :
    slack k ℓ m n w x y (a, b + c, r) = slack k ℓ m n w x y (a, b, r) - n * c := by
  simp only [slack]
  push_cast
  ring

/-- After `i` applications of the `X` operator and `j` of the `Y` operator. -/
lemma slack_iter (k ℓ m n w x y a b r c i j : ℕ) :
    slack k ℓ m n w x y (a + i * c, b + j * c, r)
      = slack k ℓ m n w x y (a, b, r) - m * (i * c) - n * (j * c) := by
  simp only [slack]
  push_cast
  ring

/-- Slack is nonincreasing in the first exponent. -/
lemma slack_le_of_fst_le (k ℓ m n w x y : ℕ) {a a' b r : ℕ} (h : a ≤ a') :
    slack k ℓ m n w x y (a', b, r) ≤ slack k ℓ m n w x y (a, b, r) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [slack_add_fst]
  have : (0 : ℤ) ≤ m * c := by positivity
  omega

/-- Slack is nonincreasing in the second exponent. -/
lemma slack_le_of_snd_le (k ℓ m n w x y : ℕ) {a b b' r : ℕ} (h : b ≤ b') :
    slack k ℓ m n w x y (a, b', r) ≤ slack k ℓ m n w x y (a, b, r) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [slack_add_snd]
  have : (0 : ℤ) ≤ n * c := by positivity
  omega

/-- **"All new slacks are positive".** If the relation starts with least slack `D` and the two
operators are applied `i` and `j` times with `c (m i + n j) < D`, the slack stays positive. -/
lemma slack_pos_iter {k ℓ m n w x y a b r c i j : ℕ} {D : ℤ}
    (hbase : D ≤ slack k ℓ m n w x y (a, b, r))
    (hiter : (m : ℤ) * (i * c) + (n : ℤ) * (j * c) < D) :
    0 < slack k ℓ m n w x y (a + i * c, b + j * c, r) := by
  rw [slack_iter]
  push_cast at hiter ⊢
  omega

/-- The same bound, for a monomial whose exponents are only bounded by the shifted ones: slack is
nonincreasing in both, so the iteration bound still gives nonnegativity. -/
lemma slack_nonneg_of_le {k ℓ m n w x y a b r c i j : ℕ} {a' b' : ℕ} {D : ℤ}
    (hbase : D ≤ slack k ℓ m n w x y (a, b, r))
    (hiter : (m : ℤ) * (i * c) + (n : ℤ) * (j * c) < D)
    (ha : a' ≤ a + i * c) (hb : b' ≤ b + j * c) :
    0 ≤ slack k ℓ m n w x y (a', b', r) := by
  have h1 : slack k ℓ m n w x y (a + i * c, b + j * c, r)
      ≤ slack k ℓ m n w x y (a', b + j * c, r) := slack_le_of_fst_le _ _ _ _ _ _ _ ha
  have h2 : slack k ℓ m n w x y (a', b + j * c, r) ≤ slack k ℓ m n w x y (a', b', r) :=
    slack_le_of_snd_le _ _ _ _ _ _ _ hb
  have h3 : 0 < slack k ℓ m n w x y (a + i * c, b + j * c, r) := slack_pos_iter hbase hiter
  omega

end JSP773.DSec1
