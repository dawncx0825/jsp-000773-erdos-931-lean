import JSP773.Interface

/-!
# Appendix A milestone M3: the arithmetic endgame of the two-pole conic

This file isolates the purely arithmetic half of `EqBAM3Conic.lean` (plan_A §3.3 steps 5–8 and
§8.4(ii)): no polynomials, no field `K`, only `ℤ` and `ℚ`.

After the geometric half we know, for the two marked blocks `V = {-1,…,-k}` and `H = {-1,…,-ℓ}`:

* the two block midpoints are `A₀ = -(k+1)/2` and `B₀ = -(ℓ+1)/2`, so that `2(v - A₀)` runs over
  the integers `k+1-2i` (`1 ≤ i ≤ k`) and `2(h - B₀)` over `ℓ+1-2j`;
* the conic relation `(v - A₀)² - L(h - B₀)² = γ` holds for every *linked* pair, i.e. for every
  `(v,h)` taken by `(f,g)` at a common parameter.  Multiplied by `4` this is
  `(k+1-2i)² - L(ℓ+1-2j)² = 4γ`, and `L = q`, `γ = g` are rational (derived upstream);
* every `i` is linked to some `j` (`h1`) and every `j` to some `i` (`h2`);
* one admissible parameter gives `(k+1+2x)² - q(ℓ+1+2y)² = 4g` with `x + k ≤ y`.

`arith` shows this is contradictory.  The chain is: the largest square on each side must
correspond (`hmax`), hence also the second largest (`hsub`, via the parity gap `sq_le_sub`:
an element of the square set below the maximum is at most the *second* maximum).  Subtracting,
`q(ℓ-2) = k-2`, so `q ≥ 1` **because `ℓ ≤ k`**.  Then `X² = q(Y² - (ℓ-1)²) + (k-1)² ≥ Y²` while
the order relation `x + k ≤ y` forces `0 < X < Y`.

Note that `q > 0` is an input: it comes from `L = (a/c)²` with `a, c` *real*, and it is the only
place where the real-coefficient hypothesis is used.  For `q < 0` the first step (`hmax`) reverses
and the argument would be different; see the file header of `EqBAM3Conic.lean`.
-/

namespace JSP773.EqB.M3

/-- Every square of the block `{k+1-2i : 1 ≤ i ≤ k}` is at most the extreme one. -/
theorem sq_le (n i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ n) : (n + 1 - 2 * i) ^ 2 ≤ (n - 1) ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ i - 1) (by linarith : (0 : ℤ) ≤ n - i)]

/-- The parity gap: an element of the square set strictly below the maximum is at most the
second maximum (the squares all have the same parity as `n-1`). -/
theorem sq_le_sub (n i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ n)
    (h : (n + 1 - 2 * i) ^ 2 < (n - 1) ^ 2) : (n + 1 - 2 * i) ^ 2 ≤ (n - 3) ^ 2 := by
  have hi2 : 2 ≤ i := by
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | h3
    · exfalso; nlinarith
    · exact h3
  have hi3 : i ≤ n - 1 := by
    rcases (by omega : i = n ∨ i ≤ n - 1) with rfl | h4
    · exfalso; nlinarith
    · exact h4
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (n - 3) - (n + 1 - 2 * i))
    (by linarith : (0 : ℤ) ≤ (n - 3) + (n + 1 - 2 * i))]

/-- The arithmetic endgame.  `h1`/`h2` are the two linkage directions, `hp` the single
admissible parameter. -/
theorem arith {k ℓ : ℤ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) {q g : ℚ} (hq : 0 < q)
    (h1 : ∀ i : ℤ, 1 ≤ i → i ≤ k → ∃ j : ℤ, 1 ≤ j ∧ j ≤ ℓ ∧
      ((k : ℚ) + 1 - 2 * i) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * j) ^ 2 = 4 * g)
    (h2 : ∀ j : ℤ, 1 ≤ j → j ≤ ℓ → ∃ i : ℤ, 1 ≤ i ∧ i ≤ k ∧
      ((k : ℚ) + 1 - 2 * i) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * j) ^ 2 = 4 * g)
    {x y : ℤ} (hx : 0 ≤ x) (hxy : x + k ≤ y)
    (hp : ((k : ℚ) + 1 + 2 * x) ^ 2 - q * ((ℓ : ℚ) + 1 + 2 * y) ^ 2 = 4 * g) : False := by
  have hk3 : (3 : ℤ) ≤ k := le_trans hℓ hk
  have hℓQ : (3 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
  have hkQ : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
  have hkℓQ : (ℓ : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  -- the maximal squares correspond
  obtain ⟨i₁, hi₁a, hi₁b, e₁⟩ := h2 1 le_rfl (by omega)
  obtain ⟨j₁, hj₁a, hj₁b, e₂⟩ := h1 1 le_rfl (by omega)
  have b₁ : ((k : ℚ) + 1 - 2 * (i₁ : ℚ)) ^ 2 ≤ ((k : ℚ) - 1) ^ 2 := by
    exact_mod_cast sq_le k i₁ hi₁a hi₁b
  have b₂ : ((ℓ : ℚ) + 1 - 2 * (j₁ : ℚ)) ^ 2 ≤ ((ℓ : ℚ) - 1) ^ 2 := by
    exact_mod_cast sq_le ℓ j₁ hj₁a hj₁b
  have d₂ : q * ((ℓ : ℚ) + 1 - 2 * (j₁ : ℚ)) ^ 2 ≤ q * ((ℓ : ℚ) - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left b₂ hq.le
  push_cast at e₁ e₂
  have hmax : q * ((ℓ : ℚ) - 1) ^ 2 + 4 * g = ((k : ℚ) - 1) ^ 2 := by linarith
  -- the second largest squares correspond
  obtain ⟨j₂, hj₂a, hj₂b, e₃⟩ := h1 2 (by omega) (by omega)
  obtain ⟨i₂, hi₂a, hi₂b, e₄⟩ := h2 2 (by omega) (by omega)
  push_cast at e₃ e₄
  -- `j₂` lies strictly below the maximum, hence at or below the second maximum
  have hlt₂ : ((ℓ : ℚ) + 1 - 2 * (j₂ : ℚ)) ^ 2 < ((ℓ : ℚ) - 1) ^ 2 := by
    have hstep : q * ((ℓ : ℚ) + 1 - 2 * (j₂ : ℚ)) ^ 2 < q * ((ℓ : ℚ) - 1) ^ 2 := by linarith
    exact lt_of_mul_lt_mul_left (by linarith [hstep]) hq.le
  have hb₂ : ((ℓ : ℚ) + 1 - 2 * (j₂ : ℚ)) ^ 2 ≤ ((ℓ : ℚ) - 3) ^ 2 := by
    have hZ : ((ℓ : ℤ) + 1 - 2 * j₂) ^ 2 < ((ℓ : ℤ) - 1) ^ 2 := by exact_mod_cast hlt₂
    exact_mod_cast sq_le_sub ℓ j₂ hj₂a hj₂b hZ
  have hsq3 : ((ℓ : ℚ) - 3) ^ 2 < ((ℓ : ℚ) - 1) ^ 2 := by linarith
  have hlt₄ : ((k : ℚ) + 1 - 2 * (i₂ : ℚ)) ^ 2 < ((k : ℚ) - 1) ^ 2 := by
    have := mul_lt_mul_of_pos_left hsq3 hq
    linarith
  have hb₄ : ((k : ℚ) + 1 - 2 * (i₂ : ℚ)) ^ 2 ≤ ((k : ℚ) - 3) ^ 2 := by
    have hZ : ((k : ℤ) + 1 - 2 * i₂) ^ 2 < ((k : ℤ) - 1) ^ 2 := by exact_mod_cast hlt₄
    exact_mod_cast sq_le_sub k i₂ hi₂a hi₂b hZ
  have hsub : q * ((ℓ : ℚ) - 3) ^ 2 + 4 * g = ((k : ℚ) - 3) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb₂ hq.le
    linarith
  -- hence `q(ℓ-2) = k-2`, so `q ≥ 1` because `ℓ ≤ k`
  have hq1 : (1 : ℚ) ≤ q := by
    have hlin : q * (4 * (ℓ : ℚ) - 8) = 4 * (k : ℚ) - 8 := by linarith
    have hpos : (0 : ℚ) < 4 * (ℓ : ℚ) - 8 := by linarith
    have : (1 : ℚ) * (4 * (ℓ : ℚ) - 8) ≤ q * (4 * (ℓ : ℚ) - 8) := by rw [hlin]; linarith
    exact le_of_mul_le_mul_right (by linarith [this]) hpos
  -- the single admissible parameter
  have hx0 : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  have hXpos : (0 : ℚ) < (k : ℚ) + 1 + 2 * (x : ℚ) := by linarith
  have hYX : (k : ℚ) + 1 + 2 * (x : ℚ) < (ℓ : ℚ) + 1 + 2 * (y : ℚ) := by
    have : (x : ℚ) + (k : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    linarith
  have hYbig : ((ℓ : ℚ) - 1) ^ 2 ≤ ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 := by
    have hy : (0 : ℚ) ≤ (y : ℚ) := by linarith [hYX]
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ 1 + (y : ℚ)) (by linarith : (0 : ℚ) ≤ (ℓ : ℚ) + y)
    linarith
  have hkl : ((ℓ : ℚ) - 1) ^ 2 ≤ ((k : ℚ) - 1) ^ 2 := by
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ (k : ℚ) - ℓ)
      (by linarith : (0 : ℚ) ≤ (k : ℚ) + ℓ - 2)
    linarith
  -- `X² ≥ Y²`, contradicting `0 < X < Y`
  have hge : ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 ≤ ((k : ℚ) + 1 + 2 * (x : ℚ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hq1
      (by linarith [hYbig] : (0 : ℚ) ≤ ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 - ((ℓ : ℚ) - 1) ^ 2)
    linarith
  have hfin := mul_pos (by linarith : (0 : ℚ) < ((ℓ : ℚ) + 1 + 2 * y) - ((k : ℚ) + 1 + 2 * x))
    (by linarith : (0 : ℚ) < ((ℓ : ℚ) + 1 + 2 * y) + ((k : ℚ) + 1 + 2 * x))
  linarith

end JSP773.EqB.M3
