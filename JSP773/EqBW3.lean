import JSP773.EqBCol
import JSP773.EqBTerm

/-!
# `w = 3`: a column relation is a local certificate

**Leaves of this file.**  For weight `3` (the cubic differential of B §2, all `e = 0`) the local
certificate degenerates to the single column equation `∑ c_{rab} C_{rab}(i, j) = 0`.

Plan: plan_B §2.4 ("w = 3 时 LocalCert 的化简"), §1.2 (the residue computation).
Paper: B §2, paragraph 3 ("the residue is a nonzero common factor independent of `r, a, b` times
the evaluation `C_{rab}(i,j)`").

Why it degenerates.  `LocalCert k 3 … p q` quantifies over `i, j ≥ 1`, `l, h ≥ 0` with
`p i + q j + l + 2h < 3`; this forces `p = q = 1`, `i = j = 1`, `l = h = 0`.  For such a monomial
and a column `(r, a, b)` (i.e. `(c,d,e,a,b) = (r, 3-r, 0, a, b)`):
* `binTS (3-r) 0 1 0 0 = 1`;
* `phi k ξ a 1 = P'(ξ) ξ^a` (because `P(ξ) = 0`: see `phi_one`);
* `rres k v_i = κ_k w_i` with `κ_k = (-1)^{k-1} / (2^{k-1} (k-1)!) ≠ 0` (see `rres_gv`), so
  `(rres k ξ · 1)^r (rres k η)^{3-r} = κ_k^3 w_i^r w_j^{3-r}`.
Hence `certTerm k v_i v_j 1 1 (colTerm (r,a,b)) 1 1 0 0 = κ_k^3 P'(v_i) P'(v_j) · C_{rab}(i,j)`,
a nonzero factor *independent of `(r, a, b)`* times the column entry.  So the certificate holds iff
the column relation does.

Hints.
* `phi_one`: expand `P(ξ + x)(ξ + x)^a` and take the coefficient of `x`; the term
  `P(ξ) · a ξ^{a-1}` drops out because `ξ` is a grid level.  `Polynomial.coeff_one_comp`-style
  reasoning, or `Polynomial.taylor` at `ξ`.
* `rres_gv`: `P'(v_i) = 2^{k-1} (-1)^{k-1-i} i! (k-1-i)!`, i.e. the cloud's `DSec1.dPg_pg` after
  `derivative (∏ (X - x_{i'}))` evaluated at `x_i` equals `dPg`; combine with `DSec1.W_pg`.
* Estimated 300 lines (mostly `phi_one` and `rres_gv`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- Peilin's residue normaliser `κ_k = (-1)^{k-1} / (2^{k-1} (k-1)!)`, so that
`1 / P'(v_i) = κ_k w_i`. -/
def kapQ (k : ℕ) : ℚ := (-1) ^ (k - 1) / (2 ^ (k - 1) * (((k - 1).factorial : ℕ) : ℚ))

/-- **Leaf (easy).** `κ_k ≠ 0`. -/
lemma kapQ_ne_zero (k : ℕ) : kapQ k ≠ 0 := by
  rw [kapQ]
  refine div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))

/-! ### `P'` at a grid level -/

/-- Distinct grid levels are distinct rationals. -/
private lemma gv_sub_ne_zero' {k l m : ℕ} (h : l ≠ m) : gv ℚ k l - gv ℚ k m ≠ 0 := by
  simp only [gv]
  intro hc
  apply h
  have hlm : (l : ℚ) = (m : ℚ) := by linarith
  exact_mod_cast hlm

/-- `P'(v_i) = ∏_{l ≠ i} (v_i - v_l)`: differentiate the split product. -/
private lemma dgP_eval' {k i : ℕ} (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i)
      = ∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l) := by
  classical
  have hsplit : gP ℚ k = (X - C (gv ℚ k i)) * ∏ l ∈ (range k).erase i, (X - C (gv ℚ k l)) := by
    rw [gP]
    exact (Finset.mul_prod_erase (range k) _ (mem_range.mpr hi)).symm
  rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  simp [Polynomial.eval_prod]

/-- **Leaf (easy).** `P'(v_i) ≠ 0`: the grid levels are pairwise distinct. -/
lemma dP_gv_ne_zero {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i) ≠ 0 := by
  classical
  rw [dgP_eval' hi]
  exact Finset.prod_ne_zero_iff.mpr fun l hl =>
    gv_sub_ne_zero' (Finset.ne_of_mem_erase hl).symm

/-- **Leaf (easy).** The first Taylor coefficient at a grid level: `[x^1] P(ξ+x)(ξ+x)^a =
P'(ξ) ξ^a`. -/
lemma phi_one {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) (a : ℕ) :
    phi k (gv ℚ k i) a 1 = (derivative (gP ℚ k)).eval (gv ℚ k i) * gv ℚ k i ^ a := by
  classical
  have hcoeff1 : ∀ Q : ℚ[X], Q.coeff 1 = (derivative Q).eval 0 := by
    intro Q
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    norm_num
  have hP0 : (gP ℚ k).eval (gv ℚ k i) = 0 := by
    rw [gP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)
  rw [phi, hcoeff1, derivative_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.derivative_comp,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
    one_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, zero_add,
    Polynomial.eval_pow, hP0, zero_mul]

/-- **Leaf (easy).** The residue at a grid level is `κ_k` times the weight `w_i`. -/
lemma rres_gv {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    rres k (gv ℚ k i) = kapQ k * gw ℚ k i := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hiK : i ≤ K := by omega
  have hpg : ∀ t : ℕ, gv ℚ (K + 1) t = DSec1.pg (𝕜 := ℚ) K t := by
    intro t
    rw [gv_pg (𝕜 := ℚ) (by omega : 1 ≤ K + 1) t]
    simp only [Nat.add_sub_cancel]
  have hdp : (derivative (gP ℚ (K + 1))).eval (gv ℚ (K + 1) i)
      = DSec1.dPg (DSec1.pg (𝕜 := ℚ) K) (K + 1) i := by
    rw [dgP_eval' hi, DSec1.dPg]
    exact Finset.prod_congr rfl fun l _ => by rw [hpg i, hpg l]
  have hgw : gw ℚ (K + 1) i
      = DSec1.cW (𝕜 := ℚ) K / DSec1.dPg (DSec1.pg (𝕜 := ℚ) K) (K + 1) i := by
    rw [gw_Wg (𝕜 := ℚ) (by omega : 1 ≤ K + 1) hi, DSec1.Wg]
    simp only [Nat.add_sub_cancel]
  have hkc : kapQ (K + 1) * DSec1.cW (𝕜 := ℚ) K = 1 := by
    have hd : (2 : ℚ) ^ K * ((K.factorial : ℕ) : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))
    have hsq : ((-1 : ℚ)) ^ K * (-1) ^ K = 1 := by rw [← mul_pow]; norm_num
    have hneg : ((-2 : ℚ)) ^ K = (-1) ^ K * 2 ^ K := by
      rw [show (-2 : ℚ) = (-1) * 2 by norm_num, mul_pow]
    rw [kapQ, DSec1.cW]
    simp only [Nat.add_sub_cancel]
    rw [hneg]
    calc (-1 : ℚ) ^ K / (2 ^ K * ((K.factorial : ℕ) : ℚ))
          * ((-1) ^ K * 2 ^ K * ((K.factorial : ℕ) : ℚ))
        = ((-1 : ℚ) ^ K * (-1) ^ K)
            * ((2 ^ K * ((K.factorial : ℕ) : ℚ)) / (2 ^ K * ((K.factorial : ℕ) : ℚ))) := by ring
      _ = 1 * 1 := by rw [hsq, div_self hd]
      _ = 1 := one_mul 1
  rw [rres, hdp, hgw, ← mul_div_assoc, hkc]

/-- **Leaf (medium).** For `w = 3` a column relation valid at the level pair `(i, j)` is the local
certificate at that pair, for every pair of local degrees. -/
theorem localCert_of_colVanish {k q p : ℕ} (hk : 4 ≤ k) (R : ColRel k q p) {i j : ℕ}
    (hi : i < k) (hj : j < k) (P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    LocalCert k 3 R.Cols colTerm R.c (gv ℚ k i) (gv ℚ k j) P Q := by
  classical
  have hk1 : 1 ≤ k := by omega
  -- the only surviving monomial of `Π'` of weight `< 3` is `x y`, with `p = q = 1`
  intro u v l h hu hv hlt
  obtain ⟨A, hA⟩ : ∃ A, P * u = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, Q * v = B := ⟨_, rfl⟩
  rw [hA, hB] at hlt
  have hA1 : 1 ≤ A := by rw [← hA]; simpa using Nat.mul_le_mul hP hu
  have hB1 : 1 ≤ B := by rw [← hB]; simpa using Nat.mul_le_mul hQ hv
  have hl : l = 0 := by omega
  have hh : h = 0 := by omega
  have hA' : A = 1 := by omega
  have hB' : B = 1 := by omega
  rw [hA'] at hA
  rw [hB'] at hB
  have hP1 : P = 1 := Nat.dvd_one.mp ⟨u, hA.symm⟩
  have hQ1 : Q = 1 := Nat.dvd_one.mp ⟨v, hB.symm⟩
  subst hP1
  subst hQ1
  have hu1 : u = 1 := by omega
  have hv1 : v = 1 := by omega
  subst hu1
  subst hv1
  subst hl
  subst hh
  -- `[T^0 S^0] ((1 + T)^d (T + S)^0) = 1`
  have hbin : ∀ dd : ℕ, binTS dd 0 (1 : ℚ) 0 0 = 1 := by
    intro dd
    rw [binTS, if_pos (Nat.zero_le 0),
      Finset.sum_eq_single 0 (fun c _ hc => if_neg (by omega))
        (fun hc => absurd (Finset.mem_range.mpr (Nat.succ_pos dd)) hc)]
    simp
  -- the certificate value of a column is a fixed nonzero multiple of its column entry
  have hterm : ∀ x ∈ R.Cols,
      R.c x * certTerm k (gv ℚ k i) (gv ℚ k j) 1 1 (colTerm x) 1 1 0 0
        = kapQ k ^ 3 * ((derivative (gP ℚ k)).eval (gv ℚ k i)
            * (derivative (gP ℚ k)).eval (gv ℚ k j)) * (R.c x * colCQ k x i j) := by
    intro x hx
    have hr3 : x.1 ≤ 3 := R.hr x hx
    obtain ⟨dd, hdd⟩ : ∃ dd, 3 - x.1 = dd := ⟨_, rfl⟩
    have hsum : x.1 + dd = 3 := by omega
    have hk3 : kapQ k ^ x.1 * kapQ k ^ dd = kapQ k ^ 3 := by rw [← pow_add, hsum]
    simp only [certTerm, colTerm, colCQ, hdd, Nat.add_zero, rres_gv hk1 hi, rres_gv hk1 hj,
      phi_one hk1 hi, phi_one hk1 hj, hbin, Nat.cast_one, mul_one, mul_pow]
    rw [← hk3]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, R.hvanish i hi j hj, mul_zero]

end JSP773.EqB
