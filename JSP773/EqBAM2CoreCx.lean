import JSP773.Interface
import JSP773.OnePoleEqual

/-!
# Appendix A, shared core: the `cx` / realness wiring (plan_A §8.5)

plan_A §8.5 lists "`cx` 的接线" as a task nobody had done: *no* cloud file outside
`JSP773/Interface.lean` ever mentions `realF`, `realG` or `IsRealPoly`, and whether `JSP773.cx`
(`Interface.lean:26`) and `JSP773.cxHom` (`OnePoleEqual.lean:17`) are definitionally equal was
flagged **UNVERIFIED**.

`cx_eq_cxHom` below settles that: they are equal by `rfl`, so `cx` *is* a ring homomorphism and
every `map_*` lemma applies to it.  The rest of the file is what M2 and M3 consume:

* `IsRealVal z` (`(cx z).im = 0`) and its closure properties — `cx` being a ring hom makes these
  one-liners;
* `IsRealPoly.leadingCoeff`, `.eval_zero`: `D.realF` / `D.realG` give realness of exactly the two
  coefficients the two-pole argument touches (plan_A §8.3(i): `c = lc(G)^{ℓ-1}/(n·lc(F)^k)`);
* `rat_pos_of_real_sq` — plan_A §8.3(i) asks for this by name;
* `cConst` and `cConst_isReal`, `cConst_ne_zero`: the constant of the extremal identity
  `Ψ_ℓ = C c · Φ_k · Δ_G` is real;
* `kappa_pos`: `κ₀ = 2m³c² > 0` as a *rational* number, which is what `Tr.conv`'s `κ` is.
  `K` carries no order, so the statement is about a `κ : ℚ` with `(κ : K) = 2m³c²`; the `x²`
  coefficient produced by `LTr.hsum_two` is an element of `K`, and `κ₀ ∈ ℚ` comes from the three
  grid values of `S₂` (plan_A §8.3(i): "c² 是有理数").

This is the only place in the Appendix A files where realness is used, and it is used **only** on
`c`: plan_A §8.3(i) ("实性用在 c 上，不是用在 ±m 上").
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqBA2

open Polynomial
open OAI.NumberTheory.Vojta.Unbounded.Four

/-! ### `cx` is `cxHom` -/

/-- **plan_A §8.5, the UNVERIFIED point:** `JSP773.cx` and `JSP773.cxHom` *are* definitionally
equal.  Hence `cx` is an injective ring homomorphism and all `map_*` lemmas apply to it. -/
theorem cx_eq_cxHom (z : K) : cx z = cxHom z := rfl

/-- The same, as an equality of functions. -/
theorem cx_fun_eq_cxHom : (cx : K → ℂ) = (cxHom : K →+* ℂ) := rfl

lemma cx_zero : cx (0 : K) = 0 := map_zero cxHom

lemma cx_one : cx (1 : K) = 1 := map_one cxHom

lemma cx_add (a b : K) : cx (a + b) = cx a + cx b := map_add cxHom a b

lemma cx_mul (a b : K) : cx (a * b) = cx a * cx b := map_mul cxHom a b

lemma cx_neg (a : K) : cx (-a) = -cx a := map_neg cxHom a

lemma cx_sub (a b : K) : cx (a - b) = cx a - cx b := map_sub cxHom a b

lemma cx_inv (a : K) : cx a⁻¹ = (cx a)⁻¹ := map_inv₀ cxHom a

lemma cx_div (a b : K) : cx (a / b) = cx a / cx b := map_div₀ cxHom a b

lemma cx_pow (a : K) (e : ℕ) : cx (a ^ e) = cx a ^ e := map_pow cxHom a e

lemma cx_natCast (e : ℕ) : cx (e : K) = (e : ℂ) := map_natCast cxHom e

lemma cx_ratCast (q : ℚ) : cx ((q : ℚ) : K) = (q : ℂ) := map_ratCast cxHom q

theorem cx_injective : Function.Injective (cx : K → ℂ) := cxHom.injective

@[simp] lemma cx_eq_zero_iff {z : K} : cx z = 0 ↔ z = 0 := by
  constructor
  · intro h; exact cx_injective (by rw [h, cx_zero])
  · rintro rfl; exact cx_zero

lemma cx_ne_zero {z : K} (hz : z ≠ 0) : cx z ≠ 0 := fun h => hz (cx_eq_zero_iff.mp h)

/-! ### Real elements -/

/-- `z : K` is real, i.e. its complex value has vanishing imaginary part.  `IsRealPoly p` is
`∀ i, IsRealVal (p.coeff i)`. -/
def IsRealVal (z : K) : Prop := (cx z).im = 0

lemma isRealVal_def {z : K} : IsRealVal z ↔ (cx z).im = 0 := Iff.rfl

lemma isRealVal_zero : IsRealVal (0 : K) := by simp [IsRealVal, cx_zero]

lemma isRealVal_one : IsRealVal (1 : K) := by simp [IsRealVal, cx_one]

lemma isRealVal_natCast (e : ℕ) : IsRealVal (e : K) := by simp [IsRealVal, cx_natCast]

lemma isRealVal_ratCast (q : ℚ) : IsRealVal ((q : ℚ) : K) := by simp [IsRealVal, cx_ratCast]

lemma IsRealVal.add {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a + b) := by
  have ha' : (cx a).im = 0 := ha
  have hb' : (cx b).im = 0 := hb
  show (cx (a + b)).im = 0
  rw [cx_add, Complex.add_im, ha', hb', add_zero]

lemma IsRealVal.neg {a : K} (ha : IsRealVal a) : IsRealVal (-a) := by
  have ha' : (cx a).im = 0 := ha
  show (cx (-a)).im = 0
  rw [cx_neg, Complex.neg_im, ha', neg_zero]

lemma IsRealVal.sub {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a - b) := by
  have ha' : (cx a).im = 0 := ha
  have hb' : (cx b).im = 0 := hb
  show (cx (a - b)).im = 0
  rw [cx_sub, Complex.sub_im, ha', hb', sub_zero]

lemma IsRealVal.mul {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a * b) := by
  have ha' : (cx a).im = 0 := ha
  have hb' : (cx b).im = 0 := hb
  show (cx (a * b)).im = 0
  rw [cx_mul, Complex.mul_im, ha', hb', mul_zero, zero_mul, add_zero]

lemma IsRealVal.inv {a : K} (ha : IsRealVal a) : IsRealVal a⁻¹ := by
  have ha' : (cx a).im = 0 := ha
  show (cx a⁻¹).im = 0
  rw [cx_inv, Complex.inv_im, ha', neg_zero, zero_div]

lemma IsRealVal.div {a b : K} (ha : IsRealVal a) (hb : IsRealVal b) : IsRealVal (a / b) := by
  rw [div_eq_mul_inv]; exact ha.mul hb.inv

lemma IsRealVal.pow {a : K} (ha : IsRealVal a) (e : ℕ) : IsRealVal (a ^ e) := by
  induction e with
  | zero => simpa using isRealVal_one
  | succ e ih => rw [pow_succ]; exact ih.mul ha

/-- The real part of a real element, as a real number; `cx z = (re z : ℂ)` for real `z`. -/
lemma cx_eq_ofReal {z : K} (hz : IsRealVal z) : cx z = ((cx z).re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact hz)

lemma isRealVal_two : IsRealVal (2 : K) := by simpa using isRealVal_natCast 2

/-! ### Realness of the coefficients `D.realF` / `D.realG` provide -/

lemma IsRealPoly.coeff {p : K[X]} (hp : IsRealPoly p) (i : ℕ) : IsRealVal (p.coeff i) := hp i

lemma IsRealPoly.leadingCoeff {p : K[X]} (hp : IsRealPoly p) : IsRealVal p.leadingCoeff :=
  hp p.natDegree

lemma IsRealPoly.eval_zero {p : K[X]} (hp : IsRealPoly p) : IsRealVal (p.eval 0) := by
  rw [← coeff_zero_eq_eval_zero]; exact hp 0

/-! ### The two consequences M2 needs -/

/-- **plan_A §8.3(i), verbatim request.**  A nonzero *real* element whose square is a rational
number has a *positive* rational square. -/
theorem rat_pos_of_real_sq {z : K} {q : ℚ} (hz : z ≠ 0) (him : IsRealVal z)
    (h : z ^ 2 = (q : K)) : 0 < q := by
  have hcx : cx z ^ 2 = (q : ℂ) := by rw [← cx_pow, h, cx_ratCast]
  have hre : ((cx z).re : ℂ) ^ 2 = (q : ℂ) := by rw [← cx_eq_ofReal him]; exact hcx
  have hq : ((cx z).re ^ 2 : ℝ) = (q : ℝ) := by
    have : (((cx z).re ^ 2 : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; push_cast at hre; exact hre
    exact_mod_cast this
  have hne : (cx z).re ≠ 0 := by
    intro h0
    exact cx_ne_zero hz (Complex.ext (by rw [Complex.zero_re]; exact h0)
      (by rw [Complex.zero_im]; exact him))
  have : (0 : ℝ) < (q : ℝ) := by rw [← hq]; positivity
  exact_mod_cast this

/-- The constant of the extremal identity `Ψ_ℓ = C c · Φ_k · Δ_G`, read off the leading
coefficients (plan_A §2.1(c), §8.3(i)): `c = lc(G)^{ℓ-1} / (n · lc(F)^k)`. -/
def cConst {k ℓ : ℕ} (D : TwoPoleData k ℓ) : K :=
  D.G.leadingCoeff ^ (ℓ - 1) / ((D.n : K) * D.F.leadingCoeff ^ k)

/-- **plan_A §8.3(i): this is the only use of `realF`/`realG` in Appendix A.** -/
theorem cConst_isReal {k ℓ : ℕ} (D : TwoPoleData k ℓ) : IsRealVal (cConst D) :=
  ((IsRealPoly.leadingCoeff D.realG).pow _).div
    ((isRealVal_natCast D.n).mul ((IsRealPoly.leadingCoeff D.realF).pow _))

lemma F_ne_zero {k ℓ : ℕ} (D : TwoPoleData k ℓ) : D.F ≠ 0 := fun h => D.F0 (by rw [h]; simp)

lemma G_ne_zero {k ℓ : ℕ} (D : TwoPoleData k ℓ) : D.G ≠ 0 := fun h => D.G0 (by rw [h]; simp)

lemma n_pos {k ℓ : ℕ} (D : TwoPoleData k ℓ) : 1 ≤ D.n := le_trans D.m_pos D.m_le

theorem cConst_ne_zero {k ℓ : ℕ} (D : TwoPoleData k ℓ) : cConst D ≠ 0 := by
  have hF : D.F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (F_ne_zero D)
  have hG : D.G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (G_ne_zero D)
  have hn : (D.n : K) ≠ 0 := by
    have := n_pos D
    exact_mod_cast Nat.cast_ne_zero.mpr (by omega : D.n ≠ 0)
  exact div_ne_zero (pow_ne_zero _ hG) (mul_ne_zero hn (pow_ne_zero _ hF))

/-- **plan_A §8.3(i): `κ₀ = 2m³c² > 0`.**  `K` has no order, so the positive quantity is the
*rational* number `κ` that represents the `x²`-coefficient `2m³c²` of `S₂`
(`JSP773.EqB.LTr.hsum_two`); `κ ∈ ℚ` because `S₂` takes rational values on the grid, and `κ > 0`
because `c` is real and nonzero.  This is the strictness of `Tr.conv` at the interior levels. -/
theorem kappa_pos {m : ℕ} {c : K} {κ : ℚ} (hm : 1 ≤ m) (hc : c ≠ 0) (hcr : IsRealVal c)
    (hκ : (κ : K) = 2 * (m : K) ^ 3 * c ^ 2) : 0 < κ := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- `κ · 2m³ = (2m³c)²` is a rational square of a nonzero real element.
  have key : ((2 * (m : K) ^ 3 * c) : K) ^ 2 = ((κ * (2 * (m : ℚ) ^ 3) : ℚ) : K) := by
    push_cast
    rw [hκ]
    ring
  have hw : (2 * (m : K) ^ 3 * c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hm0)) hc
  have hwr : IsRealVal (2 * (m : K) ^ 3 * c) :=
    (isRealVal_two.mul ((isRealVal_natCast m).pow 3)).mul hcr
  have hpos : 0 < κ * (2 * (m : ℚ) ^ 3) := rat_pos_of_real_sq hw hwr key
  have h2 : (0 : ℚ) < 2 * (m : ℚ) ^ 3 := by positivity
  by_contra hcon
  push_neg at hcon
  nlinarith

end JSP773.EqBA2
