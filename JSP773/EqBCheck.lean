import JSP773.EqBTerm

/-!
# Appendix B §5.1: the certificate checker and its soundness

**Contents.**  A *computable, kernel-friendly* checker for the local certificate of B §5.1, and the
leaf stating that it implies `LocalCert`.

Plan: plan_B §2.4 (`LocalCert` in scalar form), §3.3 ("建议的做法"), task **B11**.
Paper: B §5.1, "For every ordered pair of marked levels and every `p, q ≥ 1`, the coefficients of
all monomials `u^i v^j T^l S^h` with `p i + q j + l + 2h < w` vanish."

Everything is `Int` arithmetic on `List ℤ` (truncated convolution), so `decide +kernel` never meets
`Rat.normalize` or `Nat.gcd`.  The `ℚ`-valued `LocalCert` of `EqBTerm` is obtained by dividing by
`P'(v_i)^w P'(v_j)^w`; that is why the checker carries the cleared powers
`dPZ k i ^ (w - c - e)` and `dPZ k j ^ (w - d - e)` (note `c + e ≤ w` and `d + e ≤ w`, since
`c + d + 3e = w`).

**Soundness argument** for `localCert_of_certOK`:
* `phiZ k ξ a i = phi k ξ a i` for integral `ξ` — the convolution computes the coefficients of
  `P(ξ + x)(ξ + x)^a` (induction on the factor list; `Polynomial.coeff_mul` versus `convT`);
* `rres k (gv ℚ k i) = 1 / dPZ k i` — the derivative of `∏(X - v_{i'})` at `v_i` is
  `∏_{i' ≠ i}(v_i - v_{i'})`;
* `binTSZ d e q l h = binTS d e q l h` — the same finite sum over ℤ resp. ℚ;
* the sum over `tblSupp tb` equals the sum over the list `tb` because the keys are `Nodup`;
* finally divide by `dPZ k i ^ w * dPZ k j ^ w ≠ 0`.
* For `p + q ≥ w` the certificate is vacuous (`p i + q j ≥ p + q ≥ w` for `i, j ≥ 1`), and for
  `p, q < w` the checker's ranges `List.range w` cover all relevant `i, j, l, h`
  (`i, j ≤ p i + q j < w`, `l < w`, `2h < w`).

**Hints.**
* Prove `convT`-vs-`Polynomial.coeff_mul` once, as `convT_coeff`, then induct along `phiList`;
  `phiAt (phiTab k w A) i a d = phiZ k (gvI k i) a d` for `a ≤ A`, `d < w` is then a `List.getD`
  bookkeeping lemma (`phiList` truncated at `w` agrees with `phiList` truncated at `d + 1` in
  degree `d`).
* Keep the `Nodup` bookkeeping in one lemma (`sum_tblSupp`), it is reused by `EqBLow`.
* Estimated 450 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-! ### The checker (computable) -/

/-- The grid level as an integer (same as `EqBCol.gvZ`, repeated here to keep this file
independent of the column layer). -/
def gvI (k i : ℕ) : ℤ := 2 * (i : ℤ) - ((k : ℤ) - 1)

/-- `P'(v_i) = ∏_{i' ≠ i} (v_i - v_{i'})`, an integer. -/
def dPZ (k i : ℕ) : ℤ :=
  (((List.range k).filter fun i' => decide (i' ≠ i)).map fun i' => gvI k i - gvI k i').prod

/-- Truncated product of two coefficient lists, keeping the degrees `< N`. -/
def convT (N : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range N).map fun i => ((List.range (i + 1)).map fun j => A.getD j 0 * B.getD (i - j) 0).sum

/-- The coefficients of `P(ξ + x) (ξ + x)^a` in degrees `< N`. -/
def phiList (k : ℕ) (ξ : ℤ) (a N : ℕ) : List ℤ :=
  (((List.range k).map fun i' => [ξ - gvI k i', 1]) ++ List.replicate a [ξ, 1]).foldl
    (convT N) (1 :: List.replicate (N - 1) 0)

/-- `[x^i] P(ξ + x)(ξ + x)^a`, as an integer. -/
def phiZ (k : ℕ) (ξ : ℤ) (a i : ℕ) : ℤ := (phiList k ξ a (i + 1)).getD i 0

/-- `[T^l S^h] ((q + T)^d (T + S)^e)`, as an integer. -/
def binTSZ (d e q l h : ℕ) : ℤ :=
  if h ≤ e then
    (((List.range (d + 1)).map fun t =>
      if t + (e - h) = l then (d.choose t : ℤ) * (q : ℤ) ^ (d - t) else 0).sum) * (e.choose h : ℤ)
  else 0

/-- `P'(v_i)` for every level, computed once. -/
def dPTab (k : ℕ) : List ℤ := (List.range k).map (dPZ k)

/-- `[x^d] P(v_i + x)(v_i + x)^a` for every level `i < k`, every `a ≤ A` and every `d < w`,
computed once.  Hoisting this table out of the loops is what makes the `k = 4` check feasible:
`phiList` costs `O((k + a) w²)` big-integer products, and the naive checker would recompute it for
each of the `916 × 10496` (term, equation) pairs. -/
def phiTab (k w A : ℕ) : List (List (List ℤ)) :=
  (List.range k).map fun i => (List.range (A + 1)).map fun a => phiList k (gvI k i) a w

/-- Lookup in `phiTab`. -/
def phiAt (P : List (List (List ℤ))) (i a d : ℕ) : ℤ := ((P.getD i []).getD a []).getD d 0

/-- The largest exponent of `f` or `g` in a table. -/
def maxAB (tb : List (Term × ℤ)) : ℕ := tb.foldl (fun r ex => max r (max ex.1.a ex.1.b)) 0

/-- One cleared coefficient of `Π'` for one term: the summand of the certificate equation.
`D = dPTab k` and `P = phiTab k w (maxAB tb)`. -/
def certTermZ (w : ℕ) (D : List ℤ) (P : List (List (List ℤ))) (t : Term)
    (i j p q i' j' l h : ℕ) : ℤ :=
  (p : ℤ) ^ (t.c + t.e) * D.getD i 0 ^ (w - t.c - t.e) * D.getD j 0 ^ (w - t.d - t.e) *
    phiAt P i t.a i' * phiAt P j t.b j' * binTSZ t.d t.e q l h

/-- The cleared coefficient of `x^{i'} y^{j'} T^l S^h` in `Π'` at the level pair `(i, j)` and the
local degrees `(p, q)`. -/
def certRowZ (w : ℕ) (D : List ℤ) (P : List (List (List ℤ))) (tb : List (Term × ℤ))
    (i j p q i' j' l h : ℕ) : ℤ :=
  (tb.map fun ex => ex.2 * certTermZ w D P ex.1 i j p q i' j' l h).sum

/-- **The checker.**  All certificate equations at all `k²` ordered level pairs, all local degrees
`p, q ≥ 1` with `p + q < w`, and all monomials `x^{i'} y^{j'} T^l S^h` of weight `< w` with
`i', j' ≥ 1`.  The ranges are tight — `i' ≤ (w-1)/p`, `j' ≤ (w-1)/q`,
`l < w - p i' - q j'`, `2h < w - p i' - q j' - l` — so that the kernel only ever evaluates
`certRowZ` on tuples that really occur (`ℕ`-subtraction truncation makes the out-of-range lists
empty, which is exactly right).  The redundant guard is kept so that enlarging a range cannot
change the verdict. -/
def certOKAt (k w : ℕ) (tb : List (Term × ℤ)) (i j : ℕ) : Bool :=
  let D := dPTab k
  let P := phiTab k w (maxAB tb)
  (List.range' 1 w).all fun p => (List.range' 1 w).all fun q =>
    decide (w ≤ p + q) ||
    ((List.range' 1 ((w - 1) / p)).all fun i' =>
      (List.range' 1 ((w - 1) / q)).all fun j' =>
        (List.range (w - p * i' - q * j')).all fun l =>
          (List.range ((w - p * i' - q * j' - l + 1) / 2)).all fun h =>
            decide (w ≤ p * i' + q * j' + l + 2 * h) ||
            decide (certRowZ w D P tb i j p q i' j' l h = 0))

/-- The checker over all level pairs.  Keeping the outer loop separate (`certOKAt`) means the
`k = 4` table can be checked one level pair at a time — 16 cheap `decide +kernel` lemmas plus a
`simp [certOK, List.all]` to assemble them — without touching the soundness leaf. -/
def certOK (k w : ℕ) (tb : List (Term × ℤ)) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j => certOKAt k w tb i j

/-! ### From the checker to `LocalCert` -/

/-- The support of a coefficient table. -/
def tblSupp (tb : List (Term × ℤ)) : Finset Term := (tb.map Prod.fst).toFinset

/-- The coefficient function of a table (`0` off the support). -/
def tblCoef (tb : List (Term × ℤ)) (t : Term) : ℚ :=
  ((((tb.find? fun ex => decide (ex.1 = t)).map Prod.snd).getD 0 : ℤ) : ℚ)

/-! ### Bookkeeping lemmas (helpers; the statements above are frozen) -/

private lemma getD_map_range {α : Type*} (N d : ℕ) (f : ℕ → α) (z : α) (h : d < N) :
    ((List.range N).map f).getD d z = f d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [h]

private lemma list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma list_prod_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private lemma list_prod_filter_range {M : Type*} [CommMonoid M] (P : ℕ → Bool) (f : ℕ → M) :
    ∀ n, (((List.range n).filter P).map f).prod
      = ∏ i ∈ (Finset.range n).filter (fun i => P i = true), f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, ih,
        Finset.range_add_one, Finset.filter_insert]
      by_cases hP : P n = true
      · rw [if_pos hP, Finset.prod_insert (by simp)]
        simp [hP, mul_comm]
      · rw [if_neg hP]; simp [hP]

/-! ### The grid level, `P'(v_i)` and the residue -/

/-- The integer grid level casts to the rational one. -/
private lemma gvI_cast (k i : ℕ) : ((gvI k i : ℤ) : ℚ) = gv ℚ k i := by
  simp only [gvI, gv]; push_cast; ring

private lemma gv_sub_ne_zero {k i j : ℕ} (h : i ≠ j) : gv ℚ k i - gv ℚ k j ≠ 0 := by
  simp only [gv]
  intro hc
  apply h
  have hij : (i : ℚ) = (j : ℚ) := by linarith
  exact_mod_cast hij

/-- `P'(v_i) = ∏_{j ≠ i} (v_i - v_j)`, as a rational number. -/
private lemma dPZ_cast {k i : ℕ} : ((dPZ k i : ℤ) : ℚ)
    = ∏ j ∈ (Finset.range k).erase i, (gv ℚ k i - gv ℚ k j) := by
  rw [dPZ]
  push_cast
  rw [List.map_map, list_prod_filter_range]
  have hfe : ((Finset.range k).filter (fun j => (decide (j ≠ i)) = true))
      = (Finset.range k).erase i := by
    ext j; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
  rw [hfe]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  push_cast [gvI_cast]
  ring

/-- The derivative of the grid polynomial at a grid level is the integer `dPZ`. -/
private lemma eval_derivative_gP {k i : ℕ} (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i) = ((dPZ k i : ℤ) : ℚ) := by
  classical
  rw [dPZ_cast, gP, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
    Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro b _ hb
    have hmem : i ∈ (Finset.range k).erase b := by
      simp [Finset.mem_erase, Finset.mem_range, hi, Ne.symm hb]
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_eq_zero hmem (by ring)]
    ring
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-- `P'(v_i) ≠ 0`. -/
private lemma dPZ_ne_zero {k i : ℕ} (hi : i < k) : ((dPZ k i : ℤ) : ℚ) ≠ 0 := by
  rw [dPZ_cast, Finset.prod_ne_zero_iff]
  intro j hj
  exact gv_sub_ne_zero (Ne.symm (Finset.mem_erase.mp hj).1)

/-- The residue constant at a grid level. -/
private lemma rres_eq_dPZ {k i : ℕ} (hi : i < k) : rres k (gv ℚ k i) = 1 / ((dPZ k i : ℤ) : ℚ) := by
  rw [rres, eval_derivative_gP hi]

/-! ### The truncated convolution computes Taylor coefficients -/

/-- `L` represents `F` in degrees `< N`. -/
private def ReprQ (N : ℕ) (L : List ℤ) (F : ℚ[X]) : Prop :=
  ∀ d, d < N → ((L.getD d 0 : ℤ) : ℚ) = F.coeff d

private lemma reprQ_one {N : ℕ} : ReprQ N (1 :: List.replicate (N - 1) 0) 1 := by
  intro d _
  match d with
  | 0 => simp
  | (d + 1) =>
      have hz : ((1 : ℤ) :: List.replicate (N - 1) (0 : ℤ)).getD (d + 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD]; simp
      rw [hz]; simp [Polynomial.coeff_one]

private lemma reprQ_lin {N : ℕ} (r : ℤ) : ReprQ N [r, 1] (C ((r : ℤ) : ℚ) + X) := by
  intro d _
  have hz : ∀ e : ℕ, ([r, 1] : List ℤ).getD (e + 2) 0 = 0 := by
    intro e; rw [List.getD_eq_getElem?_getD]; simp
  match d with
  | 0 => rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]; simp
  | 1 => rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]; simp
  | (d + 2) => rw [hz, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]; simp

private lemma reprQ_convT {N : ℕ} {A B : List ℤ} {F G : ℚ[X]}
    (hA : ReprQ N A F) (hB : ReprQ N B G) : ReprQ N (convT N A B) (F * G) := by
  intro d hd
  rw [convT, getD_map_range _ _ _ _ hd, list_sum_range]
  push_cast
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hA j (by omega), hB (d - j) (by omega)]

private lemma reprQ_foldl {N : ℕ} : ∀ (rs : List ℤ) (L : List ℤ) (F : ℚ[X]), ReprQ N L F →
    ReprQ N (rs.foldl (fun acc r => convT N acc [r, 1]) L)
      (F * ((rs.map fun r => C ((r : ℤ) : ℚ) + X).prod)) := by
  intro rs
  induction rs with
  | nil => intro L F hL; simpa using hL
  | cons r rs ih =>
      intro L F hL
      have := ih (convT N L [r, 1]) (F * (C ((r : ℤ) : ℚ) + X)) (reprQ_convT hL (reprQ_lin r))
      simpa [List.foldl_cons, mul_assoc] using this

private lemma prod_lin_eq (k : ℕ) (ξ : ℤ) (a : ℕ) :
    (((((List.range k).map fun i' => ξ - gvI k i') ++ List.replicate a ξ).map
        fun r => C ((r : ℤ) : ℚ) + X).prod)
      = (gP ℚ k).comp (X + C ((ξ : ℤ) : ℚ)) * (X + C ((ξ : ℤ) : ℚ)) ^ a := by
  rw [List.map_append, List.prod_append, List.map_map, List.map_replicate, List.prod_replicate,
    list_prod_range]
  congr 1
  · rw [gP, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i' _ => ?_
    simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    push_cast [gvI_cast]
    rw [map_sub]
    ring
  · ring

private lemma phiList_repr (k : ℕ) (ξ : ℤ) (a N : ℕ) :
    ReprQ N (phiList k ξ a N)
      ((gP ℚ k).comp (X + C ((ξ : ℤ) : ℚ)) * (X + C ((ξ : ℤ) : ℚ)) ^ a) := by
  have hmap : (((List.range k).map fun i' => [ξ - gvI k i', 1]) ++ List.replicate a [ξ, 1])
      = (((List.range k).map fun i' => ξ - gvI k i') ++ List.replicate a ξ).map
          fun r => [r, 1] := by
    rw [List.map_append, List.map_map, List.map_replicate]; rfl
  rw [phiList, hmap, List.foldl_map]
  have h := reprQ_foldl (N := N)
    (((List.range k).map fun i' => ξ - gvI k i') ++ List.replicate a ξ)
    (1 :: List.replicate (N - 1) 0) 1 reprQ_one
  rwa [prod_lin_eq, one_mul] at h

/-- **The key identity**: the truncated convolution computes `phi`. -/
private lemma phiList_getD_eq_phi {k i : ℕ} (a N d : ℕ) (hd : d < N) :
    (((phiList k (gvI k i) a N).getD d 0 : ℤ) : ℚ) = phi k (gv ℚ k i) a d := by
  have h := phiList_repr k (gvI k i) a N d hd
  rw [h, phi, gvI_cast]

/-! ### Lookups in the hoisted tables -/

private lemma dPTab_getD {k i : ℕ} (hi : i < k) : (dPTab k).getD i 0 = dPZ k i := by
  rw [dPTab, getD_map_range _ _ _ _ hi]

private lemma phiAt_phiTab {k w A i a d : ℕ} (hi : i < k) (ha : a ≤ A) :
    phiAt (phiTab k w A) i a d = (phiList k (gvI k i) a w).getD d 0 := by
  rw [phiAt, phiTab, getD_map_range _ _ _ _ hi, getD_map_range _ _ _ _ (by omega : a < A + 1)]

private lemma le_maxAB_aux (l : List (Term × ℤ)) :
    ∀ r : ℕ, r ≤ l.foldl (fun r ex => max r (max ex.1.a ex.1.b)) r := by
  induction l with
  | nil => intro r; simp
  | cons x xs ih =>
      intro r
      exact le_trans (le_max_left r _) (ih (max r (max x.1.a x.1.b)))

private lemma mem_le_maxAB_aux (l : List (Term × ℤ)) {ex : Term × ℤ} (hex : ex ∈ l) :
    ∀ r : ℕ, max ex.1.a ex.1.b ≤ l.foldl (fun r ex => max r (max ex.1.a ex.1.b)) r := by
  induction l with
  | nil => simp at hex
  | cons x xs ih =>
      intro r
      rcases List.mem_cons.mp hex with h | h
      · subst h
        exact le_trans (le_max_right r _) (le_maxAB_aux xs _)
      · exact ih h _

private lemma a_le_maxAB {tb : List (Term × ℤ)} {ex : Term × ℤ} (hex : ex ∈ tb) :
    ex.1.a ≤ maxAB tb := le_trans (le_max_left _ _) (mem_le_maxAB_aux tb hex 0)

private lemma b_le_maxAB {tb : List (Term × ℤ)} {ex : Term × ℤ} (hex : ex ∈ tb) :
    ex.1.b ≤ maxAB tb := le_trans (le_max_right _ _) (mem_le_maxAB_aux tb hex 0)

/-! ### Reading the coefficient table -/

private lemma find?_key_eq {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup)
    {ex : Term × ℤ} (hex : ex ∈ tb) : tb.find? (fun e => decide (e.1 = ex.1)) = some ex := by
  induction tb with
  | nil => simp at hex
  | cons y ys ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hex with hh | hh
      · subst hh; simp only [List.find?_cons, decide_true, if_true]
      · have hne : ¬ (y.1 = ex.1) := by
          intro hc
          exact hnd.1 (hc ▸ List.mem_map.mpr ⟨ex, hh, rfl⟩)
        simp only [List.find?_cons, hne, decide_false, Bool.false_eq_true, if_false]
        exact ih hnd.2 hh

/-- With `Nodup` keys, `tblCoef` returns the recorded coefficient. -/
lemma tblCoef_of_mem {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup) {ex : Term × ℤ}
    (hex : ex ∈ tb) : tblCoef tb ex.1 = ((ex.2 : ℤ) : ℚ) := by
  rw [tblCoef, find?_key_eq hnd hex]
  simp

/-- The members of the support are the keys of the table. -/
lemma mem_tblSupp_iff {tb : List (Term × ℤ)} {t : Term} :
    t ∈ tblSupp tb ↔ ∃ ex ∈ tb, ex.1 = t := by
  rw [tblSupp, List.mem_toFinset, List.mem_map]

/-! ### The binomial table over ℤ and over ℚ -/

private lemma binTSZ_cast (d e q l h : ℕ) : ((binTSZ d e q l h : ℤ) : ℚ) = binTS d e (q : ℚ) l h := by
  rw [binTSZ, binTS]
  by_cases hh : h ≤ e
  · rw [if_pos hh, if_pos hh, list_sum_range]
    push_cast
    rfl
  · rw [if_neg hh, if_neg hh]; simp

/-! ### The checker verdict at one monomial -/

private lemma certRowZ_eq_zero {k w : ℕ} {tb : List (Term × ℤ)} (hchk : certOK k w tb = true)
    {i j : ℕ} (hi : i < k) (hj : j < k) {p q i' j' l h : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hi' : 1 ≤ i') (hj' : 1 ≤ j')
    (hlt : p * i' + q * j' + l + 2 * h < w) :
    certRowZ w (dPTab k) (phiTab k w (maxAB tb)) tb i j p q i' j' l h = 0 := by
  have hple : p ≤ p * i' := Nat.le_mul_of_pos_right p hi'
  have hqle : q ≤ q * j' := Nat.le_mul_of_pos_right q hj'
  have hpi : p * i' < w := by omega
  have hqj : q * j' < w := by omega
  have hpw : p < w := lt_of_le_of_lt (Nat.le_mul_of_pos_right p hi') hpi
  have hqw : q < w := lt_of_le_of_lt (Nat.le_mul_of_pos_right q hj') hqj
  -- descend into the two level loops
  have h2 : certOKAt k w tb i j = true := by
    simp only [certOK] at hchk
    exact List.all_eq_true.mp (List.all_eq_true.mp hchk i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
  simp only [certOKAt] at h2
  have hmp : p ∈ List.range' 1 w := List.mem_range'.mpr ⟨p - 1, by omega, by omega⟩
  have hmq : q ∈ List.range' 1 w := List.mem_range'.mpr ⟨q - 1, by omega, by omega⟩
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 p hmp) q hmq
  rw [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3
  · rw [decide_eq_true_eq] at h3; omega
  -- descend into the monomial loops
  have hmi' : i' ∈ List.range' 1 ((w - 1) / p) := by
    refine List.mem_range'.mpr ⟨i' - 1, ?_, by omega⟩
    have : i' ≤ (w - 1) / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have hmj' : j' ∈ List.range' 1 ((w - 1) / q) := by
    refine List.mem_range'.mpr ⟨j' - 1, ?_, by omega⟩
    have : j' ≤ (w - 1) / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have hml : l ∈ List.range (w - p * i' - q * j') := List.mem_range.mpr (by omega)
  have hmh : h ∈ List.range ((w - p * i' - q * j' - l + 1) / 2) := by
    refine List.mem_range.mpr ?_
    have : 2 * h + 2 ≤ w - p * i' - q * j' - l + 1 := by omega
    omega
  have h4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h3 i' hmi') j' hmj') l hml) h hmh
  rw [Bool.or_eq_true] at h4
  rcases h4 with h4 | h4
  · rw [decide_eq_true_eq] at h4; omega
  · exact of_decide_eq_true h4

/-! ### Clearing the denominators of one term -/

private lemma clear_pow (w u v ce de : ℕ) (Xq Yq : ℚ) (hX : Xq ≠ 0) (hY : Yq ≠ 0)
    (hu : w = u + ce) (hv : w = v + de) (pp A B Cc : ℚ) :
    Xq ^ w * Yq ^ w * ((1 / Xq * pp) ^ ce * (1 / Yq) ^ de * A * B * Cc)
      = pp ^ ce * Xq ^ u * Yq ^ v * A * B * Cc := by
  have hXw : Xq ^ w = Xq ^ u * Xq ^ ce := by rw [hu, pow_add]
  have hYw : Yq ^ w = Yq ^ v * Yq ^ de := by rw [hv, pow_add]
  have e1 : Xq ^ ce * (1 / Xq) ^ ce = 1 := by
    rw [← mul_pow, mul_one_div, div_self hX, one_pow]
  have e2 : Yq ^ de * (1 / Yq) ^ de = 1 := by
    rw [← mul_pow, mul_one_div, div_self hY, one_pow]
  calc Xq ^ w * Yq ^ w * ((1 / Xq * pp) ^ ce * (1 / Yq) ^ de * A * B * Cc)
      = (Xq ^ ce * (1 / Xq) ^ ce) * (Yq ^ de * (1 / Yq) ^ de) *
          (pp ^ ce * Xq ^ u * Yq ^ v * A * B * Cc) := by
        rw [hXw, hYw, mul_pow]; ring
    _ = pp ^ ce * Xq ^ u * Yq ^ v * A * B * Cc := by rw [e1, e2, one_mul, one_mul]

private lemma certTerm_cleared {k w : ℕ} {A : ℕ} {t : Term} (hwt : t.wt = w)
    (ha : t.a ≤ A) (hb : t.b ≤ A) {i j : ℕ} (hi : i < k) (hj : j < k)
    {p q i' j' l h : ℕ} (hi'w : i' < w) (hj'w : j' < w) :
    ((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        certTerm k (gv ℚ k i) (gv ℚ k j) p q t i' j' l h
      = ((certTermZ w (dPTab k) (phiTab k w A) t i j p q i' j' l h : ℤ) : ℚ) := by
  have hce : t.c + t.e ≤ w := by rw [← hwt]; simp only [Term.wt]; omega
  have hde : t.d + t.e ≤ w := by rw [← hwt]; simp only [Term.wt]; omega
  have hXd : ((dPZ k i : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hi
  have hYd : ((dPZ k j : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hj
  rw [certTermZ, dPTab_getD hi, dPTab_getD hj, phiAt_phiTab hi ha, phiAt_phiTab hj hb]
  push_cast
  rw [phiList_getD_eq_phi (k := k) (i := i) t.a w i' hi'w,
    phiList_getD_eq_phi (k := k) (i := j) t.b w j' hj'w, binTSZ_cast,
    certTerm, rres_eq_dPZ hi, rres_eq_dPZ hj]
  rw [show w - t.c - t.e = w - (t.c + t.e) by omega, show w - t.d - t.e = w - (t.d + t.e) by omega]
  exact clear_pow w (w - (t.c + t.e)) (w - (t.d + t.e)) (t.c + t.e) (t.d + t.e) _ _ hXd hYd
    (by omega) (by omega) _ _ _ _

/-! ### The soundness leaf -/

/-- **Leaf (medium–hard — plan_B task B11).** The checker implies the local certificate. -/
theorem localCert_of_certOK {k w : ℕ} {tb : List (Term × ℤ)} (hk : 4 ≤ k) (hw : 1 ≤ w)
    (hnd : (tb.map Prod.fst).Nodup) (hwt : ∀ ex ∈ tb, ex.1.wt = w)
    (hchk : certOK k w tb = true) {i j : ℕ} (hi : i < k) (hj : j < k) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    LocalCert k w (tblSupp tb) id (tblCoef tb) (gv ℚ k i) (gv ℚ k j) p q := by
  classical
  intro i' j' l h hi' hj' hlt
  have hi'w : i' < w := lt_of_le_of_lt (Nat.le_mul_of_pos_left i' hp) (by omega)
  have hj'w : j' < w := lt_of_le_of_lt (Nat.le_mul_of_pos_left j' hq) (by omega)
  -- (1) the sum over the support is the sum over the list
  have hsum : ∑ x ∈ tblSupp tb, tblCoef tb x *
        certTerm k (gv ℚ k i) (gv ℚ k j) p q (id x) i' j' l h
      = (tb.map fun ex => ((ex.2 : ℤ) : ℚ) *
          certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h).sum := by
    rw [tblSupp, List.sum_toFinset _ hnd, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ex hex => ?_)
    simp only [Function.comp_apply, id_eq]
    rw [tblCoef_of_mem hnd hex]
  rw [hsum]
  -- (2) clearing the denominators turns the sum into the checker's integer row
  have hXd : ((dPZ k i : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hi
  have hYd : ((dPZ k j : ℤ) : ℚ) ≠ 0 := dPZ_ne_zero hj
  have hmul : ((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        (tb.map fun ex => ((ex.2 : ℤ) : ℚ) *
          certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h).sum
      = ((certRowZ w (dPTab k) (phiTab k w (maxAB tb)) tb i j p q i' j' l h : ℤ) : ℚ) := by
    rw [← List.sum_map_mul_left, certRowZ, Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ex hex => ?_)
    simp only [Function.comp_apply]
    push_cast
    rw [show ((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        (((ex.2 : ℤ) : ℚ) * certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h)
      = ((ex.2 : ℤ) : ℚ) * (((dPZ k i : ℤ) : ℚ) ^ w * ((dPZ k j : ℤ) : ℚ) ^ w *
        certTerm k (gv ℚ k i) (gv ℚ k j) p q ex.1 i' j' l h) by ring]
    rw [certTerm_cleared (A := maxAB tb) (hwt ex hex) (a_le_maxAB hex) (b_le_maxAB hex)
      hi hj hi'w hj'w]
  -- (3) the checker says the row is zero
  have hrow := certRowZ_eq_zero (tb := tb) hchk hi hj hp hq hi' hj' hlt
  rw [hrow] at hmul
  simp only [Int.cast_zero] at hmul
  rcases mul_eq_zero.mp hmul with hz | hz
  · exact absurd hz (mul_ne_zero (pow_ne_zero _ hXd) (pow_ne_zero _ hYd))
  · exact hz

end JSP773.EqB
