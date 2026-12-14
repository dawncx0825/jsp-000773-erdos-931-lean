import JSP773.DCut31
import JSP773.DTwoPoleGroup

/-!
# `expoH` and `expo` have the same level sets

`DCut31`'s dictionary (`expo_eq_iff_slack_eq`, `expo_shift`, `slack_shift`) turns the filters of
§2, which are equations on the exponent, into the slack bounds that the cuts of §3 produce. The
same dictionary holds in the Laurent case, because `slack_identityH` is the exact analogue of
`slack_identity`: `expoH p + slack p` does not depend on `p` either.

Two consequences, both for `p` in the box `range A ×ˢ (range B ×ˢ range (w+1))`:

* a level set of `expoH` is a level set of the slack, and `expoH` is antitone in the slack;
* hence a level set of `expoH` **is** the corresponding level set of `expo`, for the same `k, ℓ, m,
  n, w` — so §3's combinatorial hypotheses, proved for `expo`, can be reused verbatim in the
  Laurent case. (Note that in the Laurent case `m, n` are the pole orders and the numerators have
  degrees `2m, 2n`; the cuts of §3 only ever use `ρ = n/m`, which is unchanged.)

`DCut31.lean` is read-only here.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- Both slacks of the same monomial, at `(2m, 2n)` and at `(m, n)`.

**Do not use this to pass degrees where pole orders belong.**  In the two-pole case `F₀` and `G₀`
have degrees `2m` and `2n`, so it is tempting to feed those to `slack`; this lemma is the reason
that is wrong.  `slack` is affine in the two degree slots, so `(2m, 2n)` doubles the whole slack,
while the cut `hcut` compares it against a charge built from `m` and `n` alone.  Every two-pole
statement in this development therefore passes the **pole orders** `m`, `n`, never the degrees,
and the identity below is recorded only to make that failure mode explicit.

A concrete counterexample, checked in exact integers.  Take `k = 7`, `ℓ = 4`, `m = 1`, `n = 2`,
`w = 3`, `x = y = 1`, so `A = 6`, `B = 3`, `c = w + h - 1 = 3`, and the monomial `z = (r, a, b) =
(1, 1, 0)`, i.e. `X * T`.  Then `I = -2`, `J = 2`, so the true slack is `S (m, n) = 2`, while
`S (2m, 2n) = 4`.  Against the charge `c * m = 3` of one `Δ_X` step the doubled value looks safe
(`4 > 3`), but the true one does not (`2 < 3`), and indeed one `Δ_X` really does produce a
monomial of negative slack: starting from `R = P X * T` with `P X = X (X² - 4) (X² - 16) (X² - 36)`
the coefficient of `X⁴ * T` is `2 * (1 - 7) + 3 * 8 - 6 = 6 ≠ 0`, and that monomial `(1, 4, 0)` has
slack `-1 = 2 - 3`.  The correct comparison is therefore `S (m, n) > c * (m * i + n * j)`,
equivalently `S (2m, 2n) > 2 * c * (m * i + n * j)`; `S (2m, 2n) > c * (m * i + n * j)` does **not**
suffice.  The same family shows that a single positive witness in a layer is not enough without
maximality: the layer `(1, a, 0)` of `P X * T` has slacks `2, 0, -2, -4` at `a = 1, 3, 5, 7`. -/
lemma slack_two_mul (k ℓ m n w x y : ℕ) (p : ℕ × ℕ × ℕ) :
    slack k ℓ (2 * m) (2 * n) w x y p = 2 * slack k ℓ m n w x y p := by
  simp only [slack]
  push_cast
  ring

/-- **A level set of `expoH` is a level set of the slack.** -/
theorem expoH_eq_iff_slack_eq {k ℓ m n A B w x y : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hxw : x ≤ w) (hyw : y ≤ w) {p q : ℕ × ℕ × ℕ}
    (hap : p.1 < A) (hbp : p.2.1 < B) (hrp : p.2.2 ≤ w)
    (haq : q.1 < A) (hbq : q.2.1 < B) (hrq : q.2.2 ≤ w) :
    expoH k ℓ m n A B w p = expoH k ℓ m n A B w q ↔
      slack k ℓ m n w x y p = slack k ℓ m n w x y q := by
  have hip := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl hap hbp hrp
  have hiq := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl haq hbq hrq
  constructor
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) = ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      exact_mod_cast congrArg (fun t => t) h
    linarith
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) = ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      linarith
    exact Nat.cast_injective (R := ℤ) hc

/-- **`expoH` is antitone in the slack.** -/
theorem expoH_le_iff_slack_le {k ℓ m n A B w x y : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hxw : x ≤ w) (hyw : y ≤ w) {p q : ℕ × ℕ × ℕ}
    (hap : p.1 < A) (hbp : p.2.1 < B) (hrp : p.2.2 ≤ w)
    (haq : q.1 < A) (hbq : q.2.1 < B) (hrq : q.2.2 ≤ w) :
    expoH k ℓ m n A B w p ≤ expoH k ℓ m n A B w q ↔
      slack k ℓ m n w x y q ≤ slack k ℓ m n w x y p := by
  have hip := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl hap hbp hrp
  have hiq := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl haq hbq hrq
  constructor
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) ≤ ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      exact_mod_cast h
    linarith
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) ≤ ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      linarith
    exact_mod_cast hc

/-- **A level set of `expoH` is the corresponding level set of `expo`.** -/
theorem filter_expoH_eq_filter_expo {k ℓ m n A B w x y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hxw : x ≤ w) (hyw : y ≤ w) {p₀ : ℕ × ℕ × ℕ}
    (hap₀ : p₀.1 < A) (hbp₀ : p₀.2.1 < B) (hrp₀ : p₀.2.2 ≤ w) :
    (range A ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n A B w p = expoH k ℓ m n A B w p₀)
      = (range A ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = expo k ℓ m n w p₀) := by
  refine filter_congr fun p hp => ?_
  simp only [mem_product, mem_range] at hp
  have ha : p.1 < A := hp.1
  have hb : p.2.1 < B := hp.2.1
  have hr : p.2.2 ≤ w := Nat.lt_succ_iff.mp hp.2.2
  rw [expoH_eq_iff_slack_eq (x := x) (y := y) hk hl hxw hyw ha hb hr hap₀ hbp₀ hrp₀,
    expo_eq_iff_slack_eq (x := x) (y := y) hm hn hxw hyw hr hrp₀]

end JSP773.DSec1
