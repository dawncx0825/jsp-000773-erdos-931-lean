import JSP773.DBridge
import JSP773.DTwoPoleBridge
import JSP773.DTwoPoleChange

/-!
# Appendix D: the Peilin exclusion as a hypothesis (`PeilinExcl`)

`DBridge.no_relation_peilin` and `DTwoPoleBridge.no_relation_peilin_two` have the same tail: once
the two degrees (`f.natDegree`, `g.natDegree` in the polynomial case, the pole orders `m`, `n` in
the Laurent case) are fixed, nothing downstream mentions `f`, `g`, `F`, `G` or `tstar` any more.

`PeilinExcl 𝕜 K L m n` packages that tail.  Every §4 entry point (`DGeneric.generic_no_relation`,
hence `DTies.generic_test` and `DGenData.cubic_test`, and `DRank43Thm.rank_test`) ends in exactly
one application of `no_relation_peilin`, so threading `PeilinExcl` through them in place of
`hf hg hlone` makes each of them usable in both the polynomial and the Laurent case:

* `peilinExcl_of_lone` is the one-pole instance (a thin wrapper over `no_relation_peilin`),
  so the existing statements are recovered verbatim;
* `peilinExcl_two` is the Laurent instance (a thin wrapper over `no_relation_peilin_two`).

All binders of `PeilinExcl` are explicit and in the order `Cols c u v w x y A B`, then the
hypotheses as arrows, then `p₀`, so that it can be applied positionally from inside a proof that
currently calls `no_relation_peilin` with named arguments.

**What the abstraction does not loosen** (the §4.3 caveat).  `PeilinExcl` takes the column set
`Cols` and the coefficient function `c` of the relation itself, and `hrep` is `rowsOK Cols c …`,
i.e. the relation is literally a combination of those columns; `hpos` and `huniq` then speak about
`slackT K L m n w x y p` of those same indices `p = (r, a, b) ∈ Cols`.  So a rank argument that
works in a triangular change of basis and a projection must still exhibit its relation in the span
of the **original monomial columns**, with their own indices, and those columns must be the ones of
strictly larger slack.  Slack may never be computed from projected coordinates: in the reverse
triangular region at `r = 2` the original column index of the pairing is `(A - a, B - b)`, and that
is what has to be passed here.  A full-rank conclusion that does not constrain which columns span
is not enough to produce the `Cols`, `c` that this hypothesis asks for.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The tail of `no_relation_peilin`: a coefficient table on Peilin's grids `pg K`, `pg L` whose
rows vanish at the representative levels and which has a unique least slack cannot exist, once the
two degrees are `m` and `n`.  This is the *only* place where the one-pole and the two-pole cases
differ, so §4 takes it as a hypothesis. -/
def PeilinExcl (𝕜 : Type*) [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]
    (K L m n : ℕ) : Prop :=
  ∀ (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (u v w x y A B : ℕ),
    1 ≤ x → 1 ≤ y → x ≤ w → y ≤ w →
    (∀ p ∈ Cols, p.1 ≤ w) → (∀ p ∈ Cols, p.2.1 < A) → (∀ p ∈ Cols, p.2.2 < B) →
    (∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2) →
    (∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2) →
    (∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j) →
    (∀ p ∈ Cols, c p ≠ 0 → 0 < slackT K L m n w x y p) →
    ∀ p₀ : ℕ × ℕ × ℕ, p₀ ∈ Cols → c p₀ ≠ 0 →
    (∀ p ∈ Cols, p ≠ p₀ → c p ≠ 0 →
      slackT K L m n w x y p₀ < slackT K L m n w x y p) →
    False

/-- One-pole instance: a pair of polynomials whose marked preimages differ at one point only. -/
theorem peilinExcl_of_lone {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {K L : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar) :
    PeilinExcl 𝕜 K L f.natDegree g.natDegree := by
  intro Cols c u v w x y A B hx hy hxw hyw hw hA hB hparX hparY hrep hpos p₀ hp₀ hc₀ huniq
  exact no_relation_peilin hf hg hx hy hxw hyw hlone hw hA hB hparX hparY hrep hpos hp₀ hc₀ huniq

/-- Laurent instance: `f = F/X^m`, `g = G/X^n` with matching marked preimages away from `0`. -/
theorem peilinExcl_two {F G : 𝕜[X]} {K L m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg K) F m (K + 1)).eval τ = 0 ↔ (gridL (pg L) G n (L + 1)).eval τ = 0)) :
    PeilinExcl 𝕜 K L m n := by
  intro Cols c u v w x y A B hx hy hxw hyw hw hA hB hparX hparY hrep hpos p₀ hp₀ hc₀ huniq
  exact no_relation_peilin_two hm hn hF hG hF0 hG0 hx hy hxw hyw hmatch hw hA hB hparX hparY
    hrep hpos hp₀ hc₀ huniq

/-- **`peilinExcl_two`, from the structure's own product form.**  The §4 analogue of §3.2's
`*_of_prod` corollaries: `TwoPoleData` states its matching condition as the coincidence of the
roots of the two products over `Icc 1 k` and `Icc 1 ℓ`, on the grid `-1, …, -k`, while §4 works on
Peilin's grid.  `DTwoPoleChange.toPg` (`F ↦ -2 F - (k+1) X^m`) is the change, and it fixes the pole
order, the degree `2m` and nonvanishing at `0`, hence the slack.

`PeilinExcl` mentions neither `F` nor `G`, so a caller never has to know about `toPg`. -/
theorem peilinExcl_two_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    PeilinExcl 𝕜 (k - 1) (ℓ - 1) m n := by
  refine peilinExcl_two (F := toPg F m k) (G := toPg G n ℓ) hm hn
    (toPg_natDegree (k := k) hm hF) (toPg_natDegree (k := ℓ) hn hG)
    (toPg_eval_zero (k := k) hm hF0) (toPg_eval_zero (k := ℓ) hn hG0) ?_
  rw [show k - 1 + 1 = k by omega, show ℓ - 1 + 1 = ℓ by omega]
  exact hmatch_pg_of_prod hprod

end JSP773.DSec1
