import JSP773.DBiv

/-!
# Appendix D §2: the `X`-direction operator on the coefficient family

`dxFam` is Peilin Liu's `Δ_X` of (7) read off on the coefficient family of
`R(X, Y, T) = ∑ R_{ab}(T) X^a Y^b`: the kernel `JSP773.DSec1.kX` sends the monomial `X^a T^r` to
`(X - A)^(h+r) (X + 1)^(w-r+a) - X^(w+h+a)` times `T^r`, so

```
(Δ_X R)_{a' b}(T) = ∑_{a < A} ∑_{r ≤ w} kX A w h a r a' ⬝ R_{ab}[r] ⬝ T^r .
```

Condition (3) is a statement about the Taylor coefficients `shift R t₁ t₂ A B a' b'` at a pair of
grid levels. Translating the operator into that language is a bookkeeping identity: in the bivariate
ring `Biv 𝕜 = 𝕜[T][u]`, with `u` the deviation at level `t₁`,

```
∑_{a'} u^{a'} ⬝ shift (Δ_X R) ⬝ … = (u + t₁ - A)^h ⬝ ∑_{a'} u^{a'} hom_w (shift R (t₁+1) t₂ a' b')
                                        (T (u + t₁ - A), u + t₁ + 1)
                                  - (u + t₁)^(w+h) ⬝ ∑_{a'} u^{a'} shift R t₁ t₂ a' b' ,
```

the two summands of (7): the first lives at the *next* grid level `t₁ + 1`, with `T` multiplied by
the regular factor `(u + t₁ - A)/(u + t₁ + 1)`, and the second at level `t₁` itself. `bexp` is the
common monomial-by-monomial expansion of both sides.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- `T`, as an element of `Biv 𝕜`. -/
def bT : Biv 𝕜 := C X

/-- `u + c`, as an element of `Biv 𝕜`. -/
def bu (c : 𝕜) : Biv 𝕜 := X + C (C c)

/-- **The `X`-direction operator of (7)** on the coefficient family of `R`. -/
def dxFam (R : ℕ → ℕ → 𝕜[X]) (Ag A w h : ℕ) (a' b : ℕ) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ r ∈ range (w + 1), C (kX Ag w h a r a' * (R a b).coeff r) * X ^ r

lemma dxFam_natDegree_le (R : ℕ → ℕ → 𝕜[X]) (Ag A w h a' b : ℕ) :
    (dxFam R Ag A w h a' b).natDegree ≤ w := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  rw [mem_range] at hr
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.lt_succ_iff.mp hr)

/-- The translated summand of (7), at grid level `t₁ + 1`. -/
def transl (Sh : ℕ → 𝕜[X]) (A w h : ℕ) (c₁ c₂ : 𝕜) : Biv 𝕜 :=
  ∑ a' ∈ range A, X ^ a' * (bu c₁ ^ h * homA w (Sh a') (bT * bu c₁) (bu c₂))

/-- The subtracted summand `X^(w+h) R` of (7), at grid level `t₁`. -/
def subtr (Sh : ℕ → 𝕜[X]) (A w h : ℕ) (t₁ : 𝕜) : Biv 𝕜 :=
  ∑ a' ∈ range A, X ^ a' * (bu t₁ ^ (w + h) * C (Sh a'))

/-- Both sides of the bookkeeping identity, expanded monomial by monomial. -/
def bexp (R : ℕ → ℕ → 𝕜[X]) (Ag A B w h : ℕ) (t₁ t₂ : 𝕜) (b' : ℕ) : Biv 𝕜 :=
  ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
    C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r) * X ^ r) *
      (bu (t₁ - (Ag : 𝕜)) ^ (h + r) * bu (t₁ + 1) ^ (w - r + a) - bu t₁ ^ (w + h + a))

/-! ### Bookkeeping helpers -/

private lemma sum4_comm {M : Type*} [AddCommMonoid M] (N₁ N₂ N₃ N₄ : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → M) :
    (∑ m ∈ range N₁, ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ r ∈ range N₄, f m b a r)
      = ∑ a ∈ range N₃, ∑ b ∈ range N₂, ∑ r ∈ range N₄, ∑ m ∈ range N₁, f m b a r := by
  calc (∑ m ∈ range N₁, ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ r ∈ range N₄, f m b a r)
      = ∑ b ∈ range N₂, ∑ m ∈ range N₁, ∑ a ∈ range N₃, ∑ r ∈ range N₄, f m b a r :=
        Finset.sum_comm
    _ = ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ m ∈ range N₁, ∑ r ∈ range N₄, f m b a r :=
        sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b ∈ range N₂, ∑ a ∈ range N₃, ∑ r ∈ range N₄, ∑ m ∈ range N₁, f m b a r :=
        sum_congr rfl fun b _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ range N₃, ∑ b ∈ range N₂, ∑ r ∈ range N₄, ∑ m ∈ range N₁, f m b a r :=
        Finset.sum_comm

/-- Taylor expansion: the `n`-th coefficient of `P(X + t)`. -/
private lemma coeff_comp_X_add_C {P : 𝕜[X]} {N : ℕ} (hP : P.natDegree < N) (t : 𝕜) (n : ℕ) :
    (P.comp (X + C t)).coeff n = ∑ m ∈ range N, (m.choose n : 𝕜) * t ^ (m - n) * P.coeff m := by
  have hc : P.comp (X + C t) = ∑ m ∈ range N, C (P.coeff m) * (X + C t) ^ m :=
    eval₂_eq_sum_range' (C : 𝕜 →+* 𝕜[X]) hP _
  rw [hc, finsetSum_coeff]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow]
  ring

private lemma bu_eq_map (c : 𝕜) : (bu c : Biv 𝕜) = (X + C c : 𝕜[X]).map (C : 𝕜 →+* 𝕜[X]) := by
  simp [bu]

private lemma coeff_bu_term (c₁ c₂ c₃ : 𝕜) (n₁ n₂ n₃ k : ℕ) :
    ((bu c₁ ^ n₁ * bu c₂ ^ n₂ - bu c₃ ^ n₃ : Biv 𝕜)).coeff k
      = C ((((X + C c₁) ^ n₁ * (X + C c₂) ^ n₂ - (X + C c₃) ^ n₃ : 𝕜[X])).coeff k) := by
  simp only [bu_eq_map, ← Polynomial.map_pow, ← Polynomial.map_mul, ← Polynomial.map_sub,
    coeff_map]

private lemma xfacSub_comp (Ag w h a r : ℕ) (t₁ : 𝕜) :
    (xfac (𝕜 := 𝕜) Ag w h a r - X ^ (w + h + a)).comp (X + C t₁)
      = (X + C (t₁ - (Ag : 𝕜))) ^ (h + r) * (X + C (t₁ + 1)) ^ (w - r + a)
        - (X + C t₁) ^ (w + h + a) := by
  have e1 : (X : 𝕜[X]) + C t₁ - C ((Ag : 𝕜)) = X + C (t₁ - (Ag : 𝕜)) := by
    rw [map_sub]; ring
  have e2 : (X : 𝕜[X]) + C t₁ + C (1 : 𝕜) = X + C (t₁ + 1) := by
    rw [map_add]; ring
  simp only [xfac, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  rw [e1, e2]


/-! ### Auxiliary lemmas for `bexp_eq'` -/

/-- `pow_expand` in the bivariate ring. -/
private lemma bu_pow_expand (c : 𝕜) {a A : ℕ} (ha : a < A) :
    bu c ^ a = ∑ a' ∈ range A, C (C ((a.choose a' : 𝕜) * c ^ (a - a'))) * (X : Biv 𝕜) ^ a' := by
  simp only [bu]
  rw [add_pow, Finset.sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ A))]
  · refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · intro m _ hm
    have hm' : a < m := by simpa using hm
    simp [Nat.choose_eq_zero_of_lt hm']

/-- The structure map `𝕜 → Biv 𝕜` is the double constant. -/
private lemma algMap_biv (c : 𝕜) : algebraMap 𝕜 (Biv 𝕜) c = C (C c) := by
  simp [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]

/-- A `T`-polynomial of degree `≤ w`, written out monomial by monomial inside `Biv 𝕜`. -/
private lemma C_as_sum (p : 𝕜[X]) {w : ℕ} (hp : p.natDegree ≤ w) :
    (C p : Biv 𝕜) = ∑ r ∈ range (w + 1), C (C (p.coeff r) * X ^ r) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [map_sum]

private lemma transl_aux (R : ℕ → ℕ → 𝕜[X]) (A B w h : ℕ) (t₂ : 𝕜) (b' : ℕ) (c₁ c₂ : 𝕜) :
    transl (fun a' => shift R c₂ t₂ A B a' b') A w h c₁ c₂
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r) * X ^ r) *
            (bu c₁ ^ (h + r) * bu c₂ ^ (w - r + a)) := by
  have hstep : ∀ a' ∈ range A,
      (X : Biv 𝕜) ^ a' * (bu c₁ ^ h * homA w (shift R c₂ t₂ A B a' b') (bT * bu c₁) (bu c₂))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * c₂ ^ (a - a'))) * (X : Biv 𝕜) ^ a' *
              (C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
                (bu c₁ ^ h * homA w (R a b) (bT * bu c₁) (bu c₂))) := by
    intro a' _
    have e : homA w (shift R c₂ t₂ A B a' b') (bT * bu c₁) (bu c₂)
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * c₂ ^ (a - a'))) * C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
              homA w (R a b) (bT * bu c₁) (bu c₂) := by
      simp only [shift]
      rw [homA_finsum]
      refine sum_congr rfl fun a _ => ?_
      rw [homA_finsum]
      refine sum_congr rfl fun b _ => ?_
      rw [homA_C_mul, algMap_biv, map_mul, map_mul]
    rw [e]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [transl]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand c₂ (mem_range.mp ha), homA_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [algMap_biv, Finset.mul_sum, Nat.succ_eq_add_one]
  refine sum_congr rfl fun r _ => ?_
  simp only [bT, map_mul, map_pow, mul_pow]
  ring

private lemma subtr_aux (R : ℕ → ℕ → 𝕜[X]) {A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (b' : ℕ) :
    subtr (fun a' => shift R t₁ t₂ A B a' b') A w h t₁
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r) * X ^ r) *
            bu t₁ ^ (w + h + a) := by
  have hstep : ∀ a' ∈ range A,
      (X : Biv 𝕜) ^ a' * (bu t₁ ^ (w + h) * C (shift R t₁ t₂ A B a' b'))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) * (X : Biv 𝕜) ^ a' *
              (C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
                (bu t₁ ^ (w + h) * C (R a b))) := by
    intro a' _
    simp only [shift, map_sum, map_mul, map_pow, Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [subtr]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand t₁ (mem_range.mp ha), C_as_sum (R a b) (hR a b)]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [map_mul, map_pow]
  ring

/-- The `u`-coefficients of `bexp` are the Taylor coefficients of `Δ_X R`. -/
theorem bexp_coeff (R : ℕ → ℕ → 𝕜[X]) {Ag A B w h A'' : ℕ} (hA'' : A + w + h ≤ A'')
    (t₁ t₂ : 𝕜) (a'' b' : ℕ) :
    (bexp R Ag A B w h t₁ t₂ b').coeff a'' = shift (dxFam R Ag A w h) t₁ t₂ A'' B a'' b' := by
  have key : ∀ a ∈ range A, ∀ r ∈ range (w + 1),
      ((((X + C (t₁ - (Ag : 𝕜))) ^ (h + r) * (X + C (t₁ + 1)) ^ (w - r + a)
          - (X + C t₁) ^ (w + h + a) : 𝕜[X])).coeff a'')
        = ∑ m ∈ range A'', (m.choose a'' : 𝕜) * t₁ ^ (m - a'') * kX Ag w h a r m := by
    intro a ha r hr
    rw [mem_range] at ha hr
    have hrw : r ≤ w := Nat.lt_succ_iff.mp hr
    have hdeg : (xfac (𝕜 := 𝕜) Ag w h a r - X ^ (w + h + a)).natDegree < A'' := by
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans ?_) (show w + h + a < A'' by omega)
      rw [xfac_natDegree hrw, natDegree_X_pow]
      exact le_of_eq (max_self _)
    rw [← xfacSub_comp, coeff_comp_X_add_C hdeg]
    rfl
  have hL : (bexp R Ag A B w h t₁ t₂ b').coeff a''
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C ((b.choose b' : 𝕜) * t₂ ^ (b - b') * (R a b).coeff r
            * ((((X + C (t₁ - (Ag : 𝕜))) ^ (h + r) * (X + C (t₁ + 1)) ^ (w - r + a)
                - (X + C t₁) ^ (w + h + a) : 𝕜[X])).coeff a'')) * X ^ r := by
    unfold bexp
    simp only [finsetSum_coeff]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, coeff_bu_term]
    simp only [map_mul, map_pow]
    ring
  have hR : shift (dxFam R Ag A w h) t₁ t₂ A'' B a'' b'
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1), ∑ m ∈ range A'',
          C ((m.choose a'' : 𝕜) * t₁ ^ (m - a'') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
            (C (kX Ag w h a r m * (R a b).coeff r) * X ^ r) := by
    unfold shift dxFam
    simp only [Finset.mul_sum]
    exact sum4_comm _ _ _ _ _
  rw [hL, hR]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun r hr => ?_
  rw [key a ha r hr, Finset.mul_sum, map_sum, Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow]
  ring

/-- `bexp` is the difference of the two summands of (7). -/
theorem bexp_eq (R : ℕ → ℕ → 𝕜[X]) {Ag A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (b' : ℕ) :
    bexp R Ag A B w h t₁ t₂ b'
      = transl (fun a' => shift R (t₁ + 1) t₂ A B a' b') A w h (t₁ - (Ag : 𝕜)) (t₁ + 1)
        - subtr (fun a' => shift R t₁ t₂ A B a' b') A w h t₁ := by
  rw [transl_aux, subtr_aux R hR]
  simp only [bexp, mul_sub, Finset.sum_sub_distrib]


/-! ## The `Y`-direction operator

Everything above has a mirror image in the second variable. The kernel `JSP773.DSec1.kY` sends
`Y^b T^r` to `(Y - B)^(w+h-r) (Y + 1)^(r+b)` times `T^r`, i.e. `T` is now multiplied by the
*reciprocal* regular factor `(Y + 1)/(Y - B)`, so in `translY` the homogenising variable carrying
`T` is the one at the next level and the prefactor sits on the other. The subtracted summand is
literally `subtr` again, read in the second variable.
-/

/-- **The `Y`-direction operator of (7)** on the coefficient family of `R`. -/
def dyFam (R : ℕ → ℕ → 𝕜[X]) (Bg B w h : ℕ) (a b' : ℕ) : 𝕜[X] :=
  ∑ b ∈ range B, ∑ r ∈ range (w + 1), C (kY Bg w h b r b' * (R a b).coeff r) * X ^ r

lemma dyFam_natDegree_le (R : ℕ → ℕ → 𝕜[X]) (Bg B w h a b' : ℕ) :
    (dyFam R Bg B w h a b').natDegree ≤ w := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  rw [mem_range] at hr
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.lt_succ_iff.mp hr)

/-- The translated summand of (7) in the `Y` direction, at grid level `t₂ + 1`. -/
def translY (Sh : ℕ → 𝕜[X]) (B w h : ℕ) (d₁ d₂ : 𝕜) : Biv 𝕜 :=
  ∑ b' ∈ range B, X ^ b' * (bu d₁ ^ h * homA w (Sh b') (bT * bu d₂) (bu d₁))

/-- Both sides of the `Y`-direction bookkeeping identity, expanded monomial by monomial. -/
def bexpY (R : ℕ → ℕ → 𝕜[X]) (Bg A B w h : ℕ) (t₁ t₂ : 𝕜) (a' : ℕ) : Biv 𝕜 :=
  ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
    C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r) * X ^ r) *
      (bu (t₂ - (Bg : 𝕜)) ^ (w + h - r) * bu (t₂ + 1) ^ (r + b) - bu t₂ ^ (w + h + b))

private lemma sum3_comm {M : Type*} [AddCommMonoid M] (N₁ N₂ N₃ : ℕ) (f : ℕ → ℕ → ℕ → M) :
    (∑ m ∈ range N₁, ∑ b ∈ range N₂, ∑ r ∈ range N₃, f m b r)
      = ∑ b ∈ range N₂, ∑ r ∈ range N₃, ∑ m ∈ range N₁, f m b r := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => Finset.sum_comm

private lemma yfacSub_comp (Bg w h b r : ℕ) (t₂ : 𝕜) :
    (yfac (𝕜 := 𝕜) Bg w h b r - X ^ (w + h + b)).comp (X + C t₂)
      = (X + C (t₂ - (Bg : 𝕜))) ^ (w + h - r) * (X + C (t₂ + 1)) ^ (r + b)
        - (X + C t₂) ^ (w + h + b) := by
  have e1 : (X : 𝕜[X]) + C t₂ - C ((Bg : 𝕜)) = X + C (t₂ - (Bg : 𝕜)) := by
    rw [map_sub]; ring
  have e2 : (X : 𝕜[X]) + C t₂ + C (1 : 𝕜) = X + C (t₂ + 1) := by
    rw [map_add]; ring
  simp only [yfac, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  rw [e1, e2]

private lemma translY_aux (R : ℕ → ℕ → 𝕜[X]) (A B w h : ℕ) (t₁ : 𝕜) (a' : ℕ) (d₁ d₂ : 𝕜) :
    translY (fun b' => shift R t₁ d₂ A B a' b') B w h d₁ d₂
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r) * X ^ r) *
            (bu d₁ ^ (w + h - r) * bu d₂ ^ (r + b)) := by
  have hstep : ∀ b' ∈ range B,
      (X : Biv 𝕜) ^ b' * (bu d₁ ^ h * homA w (shift R t₁ d₂ A B a' b') (bT * bu d₂) (bu d₁))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((b.choose b' : 𝕜) * d₂ ^ (b - b'))) * (X : Biv 𝕜) ^ b' *
              (C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) *
                (bu d₁ ^ h * homA w (R a b) (bT * bu d₂) (bu d₁))) := by
    intro b' _
    have e : homA w (shift R t₁ d₂ A B a' b') (bT * bu d₂) (bu d₁)
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) * C (C ((b.choose b' : 𝕜) * d₂ ^ (b - b'))) *
              homA w (R a b) (bT * bu d₂) (bu d₁) := by
      simp only [shift]
      rw [homA_finsum]
      refine sum_congr rfl fun a _ => ?_
      rw [homA_finsum]
      refine sum_congr rfl fun b _ => ?_
      rw [homA_C_mul, algMap_biv, map_mul, map_mul]
    rw [e]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [translY]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand d₂ (mem_range.mp hb), homA_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [algMap_biv, Finset.mul_sum, Nat.succ_eq_add_one]
  refine sum_congr rfl fun r hr => ?_
  have hrw : r ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [show w + h - r = w - r + h from by omega]
  simp only [bT, map_mul, map_pow, mul_pow]
  ring

private lemma subtrY_aux (R : ℕ → ℕ → 𝕜[X]) {A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (a' : ℕ) :
    subtr (fun b' => shift R t₁ t₂ A B a' b') B w h t₂
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r) * X ^ r) *
            bu t₂ ^ (w + h + b) := by
  have hstep : ∀ b' ∈ range B,
      (X : Biv 𝕜) ^ b' * (bu t₂ ^ (w + h) * C (shift R t₁ t₂ A B a' b'))
        = ∑ a ∈ range A, ∑ b ∈ range B,
            C (C ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) * (X : Biv 𝕜) ^ b' *
              (C (C ((a.choose a' : 𝕜) * t₁ ^ (a - a'))) *
                (bu t₂ ^ (w + h) * C (R a b))) := by
    intro b' _
    simp only [shift, map_sum, map_mul, map_pow, Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [subtr]
  refine (sum_congr rfl hstep).trans ?_
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  rw [← Finset.sum_mul, ← bu_pow_expand t₂ (mem_range.mp hb), C_as_sum (R a b) (hR a b)]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [map_mul, map_pow]
  ring

/-- The `v`-coefficients of `bexpY` are the Taylor coefficients of `Δ_Y R`. -/
theorem bexpY_coeff (R : ℕ → ℕ → 𝕜[X]) {Bg A B w h B'' : ℕ} (hB'' : B + w + h ≤ B'')
    (t₁ t₂ : 𝕜) (a' b'' : ℕ) :
    (bexpY R Bg A B w h t₁ t₂ a').coeff b'' = shift (dyFam R Bg B w h) t₁ t₂ A B'' a' b'' := by
  have key : ∀ b ∈ range B, ∀ r ∈ range (w + 1),
      ((((X + C (t₂ - (Bg : 𝕜))) ^ (w + h - r) * (X + C (t₂ + 1)) ^ (r + b)
          - (X + C t₂) ^ (w + h + b) : 𝕜[X])).coeff b'')
        = ∑ m ∈ range B'', (m.choose b'' : 𝕜) * t₂ ^ (m - b'') * kY Bg w h b r m := by
    intro b hb r hr
    rw [mem_range] at hb hr
    have hrw : r ≤ w + h := by omega
    have hdeg : (yfac (𝕜 := 𝕜) Bg w h b r - X ^ (w + h + b)).natDegree < B'' := by
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans ?_) (show w + h + b < B'' by omega)
      rw [yfac_natDegree hrw, natDegree_X_pow]
      exact le_of_eq (max_self _)
    rw [← yfacSub_comp, coeff_comp_X_add_C hdeg]
    rfl
  have hL : (bexpY R Bg A B w h t₁ t₂ a').coeff b''
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1),
          C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * (R a b).coeff r
            * ((((X + C (t₂ - (Bg : 𝕜))) ^ (w + h - r) * (X + C (t₂ + 1)) ^ (r + b)
                - (X + C t₂) ^ (w + h + b) : 𝕜[X])).coeff b'')) * X ^ r := by
    unfold bexpY
    simp only [finsetSum_coeff]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, coeff_bu_term]
    simp only [map_mul, map_pow]
    ring
  have hR : shift (dyFam R Bg B w h) t₁ t₂ A B'' a' b''
      = ∑ a ∈ range A, ∑ b ∈ range B, ∑ r ∈ range (w + 1), ∑ m ∈ range B'',
          C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((m.choose b'' : 𝕜) * t₂ ^ (m - b''))) *
            (C (kY Bg w h b r m * (R a b).coeff r) * X ^ r) := by
    unfold shift dyFam
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum3_comm _ _ _ _
  rw [hL, hR]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => sum_congr rfl fun r hr => ?_
  rw [key b hb r hr, Finset.mul_sum, map_sum, Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow]
  ring

/-- `bexpY` is the difference of the two summands of (7) in the `Y` direction. -/
theorem bexpY_eq (R : ℕ → ℕ → 𝕜[X]) {Bg A B w h : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (a' : ℕ) :
    bexpY R Bg A B w h t₁ t₂ a'
      = translY (fun b' => shift R t₁ (t₂ + 1) A B a' b') B w h (t₂ - (Bg : 𝕜)) (t₂ + 1)
        - subtr (fun b' => shift R t₁ t₂ A B a' b') B w h t₂ := by
  rw [translY_aux, subtrY_aux R hR]
  simp only [bexpY, mul_sub, Finset.sum_sub_distrib]

end JSP773.DSec1
