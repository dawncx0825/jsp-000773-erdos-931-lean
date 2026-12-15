import JSP773.EqBRatFunc
import JSP773.DPeilin

/-!
# Appendix B: the grid, the differential terms `U^c V^d Z^e`, and the local certificate

Definition layer for Appendix B (equal lengths `k = ℓ ≥ 4`), shared by the cubic differential of
B §2 (the case `w = 3`, `e = 0`) and the tables of B §5 (`k = 4, 5, 6`).

Conventions (plan_B §1.0, INTERFACE-BC §4 is *not* followed here: we keep Peilin's **centred**
grid, because the three coefficient tables and `DSec1.no_relation_peilin` are stated for it):

* `gv 𝕜 k i = 2i - (k-1)` is the grid level `v_i`; it agrees with the cloud's `DSec1.pg (k-1) i`.
* `gw 𝕜 k i = (-1)^i C(k-1, i)` is the residue weight `w_i`; it agrees with `DSec1.Wg (k-1) i`.
* `gP 𝕜 k = ∏_{i<k} (X - v_i)` is `P`.
* All *combinatorial* data (columns, coefficient tables, local certificates) lives over `ℚ`;
  `𝕜` only appears in the analytic layer, through the cast lemmas of this file.

The analytic layer works on `RatFunc 𝕜` with the frozen interface `JSP773.RF`:
`Uf k f = f' / P(f)`, `Zf k f g = U(f) U(g)' - U(f)' U(g)`,
`termV k f g (c,d,e,a,b) = P(f) P(g) f^a g^b U(f)^c U(g)^d Z^e`, and
`Jv k s tm Cc f g = ∑ C_x · termV (tm x)`.

`LocalCert` is the scalar certificate of plan_B §1.6/§2.4: the coefficient of every monomial
`x^i y^j T^l S^h` of weight `< w` in
`Π' = ∑ C (rp)^{c+e} r'^{d+e} P(ξ+x)(ξ+x)^a P(η+y)(η+y)^b (q+T)^d (T+S)^e`
vanishes. `phi k ξ a i = [x^i] P(ξ+x)(ξ+x)^a` and `binTS d e q l h = [T^l S^h] (q+T)^d (T+S)^e`.
Note `phi k ξ a 0 = P(ξ) ξ^a = 0` for a grid level `ξ`, which is why `i, j ≥ 1` may be assumed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace JSP773.EqB

open Polynomial Finset

/-! ### Grid -/

/-- Appendix B's grid level `v_i = 2i - (k-1)`. -/
def gv (𝕜 : Type*) [Field 𝕜] (k i : ℕ) : 𝕜 := 2 * (i : 𝕜) - ((k : 𝕜) - 1)

/-- Appendix B's residue weight `w_i = (-1)^i C(k-1, i)`. -/
def gw (𝕜 : Type*) [Field 𝕜] (k i : ℕ) : 𝕜 := (-1) ^ i * ((k - 1).choose i : 𝕜)

/-- The grid polynomial `P(X) = ∏_{i<k} (X - v_i)`. -/
def gP (𝕜 : Type*) [Field 𝕜] (k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (X - C (gv 𝕜 k i))

section casts

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Cast lemma** (trivial). -/
lemma gv_cast (k i : ℕ) : ((gv ℚ k i : ℚ) : 𝕜) = gv 𝕜 k i := by
  simp only [gv, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]

/-- **Cast lemma** (trivial). -/
lemma gw_cast (k i : ℕ) : ((gw ℚ k i : ℚ) : 𝕜) = gw 𝕜 k i := by
  simp only [gw, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]

/-- The centred grid is the cloud's `pg (k-1)`. -/
lemma gv_pg {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : gv 𝕜 k i = DSec1.pg (k - 1) i := by
  rw [gv, DSec1.pg, Nat.cast_sub hk, Nat.cast_one]

/-- The residue weight is the cloud's `Wg (k-1)`. -/
lemma gw_Wg {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) : gw 𝕜 k i = DSec1.Wg (k - 1) i := by
  rw [DSec1.Wg, DSec1.W_pg (by omega), gw]

/-- `P` is the grid polynomial of the cloud layer (`gridP` with `f = X`). -/
lemma gP_cast (k : ℕ) : (gP ℚ k).map (algebraMap ℚ 𝕜) = gP 𝕜 k := by
  simp only [gP, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  exact prod_congr rfl fun i _ => by rw [show algebraMap ℚ 𝕜 (gv ℚ k i) = gv 𝕜 k i from gv_cast k i]

end casts

/-! ### Terms -/

/-- An exponent vector of `P(f)P(g) f^a g^b U^c V^d Z^e`. -/
structure Term where
  /-- exponent of `U = f'/P(f)` -/
  c : ℕ
  /-- exponent of `V = g'/P(g)` -/
  d : ℕ
  /-- exponent of `Z = U V' - U' V` -/
  e : ℕ
  /-- exponent of `f` -/
  a : ℕ
  /-- exponent of `g` -/
  b : ℕ
deriving DecidableEq, Repr

namespace Term

/-- The weight `c + d + 3e`. -/
def wt (t : Term) : ℕ := t.c + t.d + 3 * t.e

/-- `I = (k-1)(c+e) - k - a` (B §5.2). -/
def Iv (k : ℕ) (t : Term) : ℤ := ((k : ℤ) - 1) * ((t.c : ℤ) + t.e) - (k : ℤ) - (t.a : ℤ)

/-- `L = (k-1)(d+e) - k - b` (B §5.2). -/
def Lv (k : ℕ) (t : Term) : ℤ := ((k : ℤ) - 1) * ((t.d : ℤ) + t.e) - (k : ℤ) - (t.b : ℤ)

/-- The slack `I m + L n`: the order of vanishing of the term at the poles of the coordinates,
up to the weight. -/
def slack (k m n : ℕ) (t : Term) : ℤ := t.Iv k * (m : ℤ) + t.Lv k * (n : ℤ)

end Term

/-! ### The differential -/

section analytic

variable {𝕜 : Type*} [Field 𝕜]

/-- `P(f)` for a rational function `f`. -/
def Pat (k : ℕ) (f : RatFunc 𝕜) : RatFunc 𝕜 := ∏ i ∈ range k, (f - RatFunc.C (gv 𝕜 k i))

/-- `U = f' / P(f)`. -/
def Uf (k : ℕ) (f : RatFunc 𝕜) : RatFunc 𝕜 := RF.deriv f / Pat k f

/-- `Z = U(f) U(g)' - U(f)' U(g)`, the Wronskian of the two logarithmic coordinates. -/
def Zf (k : ℕ) (f g : RatFunc 𝕜) : RatFunc 𝕜 :=
  Uf k f * RF.deriv (Uf k g) - RF.deriv (Uf k f) * Uf k g

/-- The monomial `P(f) P(g) f^a g^b U^c V^d Z^e`. -/
def termV (k : ℕ) (f g : RatFunc 𝕜) (t : Term) : RatFunc 𝕜 :=
  Pat k f * Pat k g * f ^ t.a * g ^ t.b * Uf k f ^ t.c * Uf k g ^ t.d * Zf k f g ^ t.e

/-- `J = P(f)P(g) ∑ C_x f^a g^b U^c V^d Z^e`, the differential of B §2 / B §5. -/
def Jv {ι : Type*} (k : ℕ) (s : Finset ι) (tm : ι → Term) (Cc : ι → ℚ) (f g : RatFunc 𝕜) :
    RatFunc 𝕜 :=
  ∑ x ∈ s, RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x)

/-- `τ` is a *marked point* of `f`: `f` takes a grid value there, i.e. `P(f)` vanishes at `τ`. -/
def IsMark (k : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) : Prop :=
  ∃ i < k, 0 < RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i))

/-- The one-pole coordinate: a polynomial. -/
abbrev polyF (F : 𝕜[X]) : RatFunc 𝕜 := RF.ofPoly F

/-- The two-pole coordinate `F / t^m`. -/
abbrev lauF (F : 𝕜[X]) (m : ℕ) : RatFunc 𝕜 := RF.ofPoly F / RF.ofPoly (X ^ m)

end analytic

/-! ### The local certificate -/

/-- `r_ξ = 1 / P'(ξ)`, the residue constant at the grid level `ξ`. -/
def rres (k : ℕ) (ξ : ℚ) : ℚ := 1 / (derivative (gP ℚ k)).eval ξ

/-- `phi k ξ a i = [x^i] P(ξ + x) (ξ + x)^a`.  For a grid level `ξ` one has `phi k ξ a 0 = 0`. -/
def phi (k : ℕ) (ξ : ℚ) (a i : ℕ) : ℚ :=
  (((gP ℚ k).comp (X + C ξ)) * (X + C ξ) ^ a).coeff i

/-- `binTS d e q l h = [T^l S^h] ((q + T)^d (T + S)^e)`.  The monomial `T^l S^h` needs `h ≤ e` and
`l ≥ e - h`; the surviving binomial index is `t = l - (e - h) ≤ d`. -/
def binTS (d e : ℕ) (q : ℚ) (l h : ℕ) : ℚ :=
  if h ≤ e then
    (∑ t ∈ range (d + 1), if t + (e - h) = l then (d.choose t : ℚ) * q ^ (d - t) else 0) *
      (e.choose h : ℚ)
  else 0

/-- The coefficient of `x^i y^j T^l S^h` in `Π'`, for the single term `t` (plan_B §1.6, §2.4):
`C · (r_ξ p)^{c+e} r_η^{d+e} · φ(ξ, a, i) · φ(η, b, j) · [T^l S^h]((q+T)^d (T+S)^e)`. -/
def certTerm (k : ℕ) (ξ η : ℚ) (p q : ℕ) (t : Term) (i j l h : ℕ) : ℚ :=
  (rres k ξ * p) ^ (t.c + t.e) * rres k η ^ (t.d + t.e) *
    phi k ξ t.a i * phi k η t.b j * binTS t.d t.e (q : ℚ) l h

/-- **The local certificate** `LC(ξ, η, p, q)` of B §5.1 in the intrinsic form of plan_B §1.6:
every monomial `x^i y^j T^l S^h` of `Π'` of weight `p i + q j + l + 2h < w` has coefficient zero.
Monomials with `i = 0` or `j = 0` vanish automatically (`phi k ξ a 0 = 0` at a grid level), so
quantifying over `i, j ≥ 1` loses nothing and makes `LocalCert` vacuous once `p + q ≥ w`. -/
def LocalCert {ι : Type*} (k w : ℕ) (s : Finset ι) (tm : ι → Term) (Cc : ι → ℚ)
    (ξ η : ℚ) (p q : ℕ) : Prop :=
  ∀ i j l h : ℕ, 1 ≤ i → 1 ≤ j → p * i + q * j + l + 2 * h < w →
    ∑ x ∈ s, Cc x * certTerm k ξ η p q (tm x) i j l h = 0

end JSP773.EqB
