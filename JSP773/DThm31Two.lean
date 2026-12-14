import JSP773.DGen31b
import JSP773.DTwoPoleExcl
import JSP773.DTwoPoleChange

/-!
# §3.1 for the two-pole (Laurent) case

`DGen31b` carries §3.1's whole chain with the pole orders abstract, and `DTwoPoleExcl` discharges
its one hypothesis in the Laurent case.  Putting the two together gives §3.1's entry point with
`f`, `g`, `hlone` replaced by `F₀`, `G₀`, `hmatch`: for `108 ≤ ℓ ≤ k`, the manuscript's slope
window (1), there is no Laurent relation either -- for every `p ≥ 2`, since `DGen31b` carries
`DPar31`'s weighted cut too.

`hmatch` is stated on the integer grid, the one §2 and §3 use; `DTwoPoleChange.hmatch_int_of_prod`
produces it from the product form `TwoPoleData` states, with `F₀ := toInt F m`, `G₀ := toInt G n`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **The Laurent exclusion, in the form §3.1's chain asks for.** -/
theorem towerExcl_three_two {F₀ G₀ : 𝕜[X]} {k ℓ m n Ag Bg : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0)) :
    TowerExclAll cA cB k ℓ Ag Bg m n := by
  intro A₀ B₀ s₀ R hR hT E₀ G r₀ hmax hGset hGmem hA hB p₀ hp₀ hcut κ ρ hρ hlin hle₀ hcard₀
    hinj₀ p₁ hp₁ hp₁r
  exact exclusion_of_tower_two hm hn hk hl hF hG hF0 hG0 hcA hcB (by norm_num) hR
    (by norm_num) (by norm_num) hmatch hT hmax hGset hGmem hA hB hp₀ hcut hρ hlin hle₀ hcard₀
    hinj₀ hp₁ hp₁r

/-- **§3.1 under (1), two-pole case, for every `16 ≤ p`.**  `ρ = n/m = p/q` in lowest terms with
`m`, `n` the pole orders, `108 ≤ ℓ ≤ k`, the window `(k-1)/ℓ ≤ ρ < k/(ℓ-1)`, and `16 ≤ p`. -/
theorem excluded_of_cond1_p16_two {F₀ G₀ : 𝕜[X]} {k ℓ m n Ag Bg : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hp16 : 16 ≤ pn) (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_p16_gen hm hn hcA hcB hAg hBg hq1 hqp hcop hp16 hl108 hlk hrho hA hB
    (towerExcl_three_two hm hn (by omega) (by omega) hF hG hF0 hG0 hcA hcB hmatch)

/-- **§3.1 under (1), two-pole case, for every `p ≥ 2`.**  `ρ = n/m = p/q` in lowest terms with
`m`, `n` the pole orders, `108 ≤ ℓ ≤ k` and the window `(k-1)/ℓ ≤ ρ < k/(ℓ-1)`.  No lower bound on
`p`: the weighted cut of `DPar31`, carried over to abstract pole orders in `DGen31b`, pays for the
tower out of the spacing of the parity class instead of a uniform shrink.  This is the statement
downstream should cite; `excluded_of_cond1_p16_two` above is kept only as the record of how the
bound came down. -/
theorem excluded_of_cond1_all_two {F₀ G₀ : 𝕜[X]} {k ℓ m n Ag Bg : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_all_gen hm hn hcA hcB hAg hBg (by omega) hq1 hqp hcop hl108 hlk hrho hA hB
    (towerExcl_three_two hm hn (by omega) (by omega) hF hG hF0 hG0 hcA hcB hmatch)

/-- The same from the product form, with the grid change done here. -/
theorem excluded_of_cond1_all_two_of_prod {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_all_two hm hn (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg hBg
    (hmatch_int_of_prod hprod) hq1 hqp hcop hl108 hlk hrho hA hB

end JSP773.DSec1
