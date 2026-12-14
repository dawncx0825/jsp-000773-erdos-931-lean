/-
Appendix D, §4.1 → the interface: from the coverage layer's exit `wired_{k}_{l}` to
`IsEmpty (OnePoleData k ℓ)`.

`wired_{k}_{l}` asks for `f, g : ℂ[X]`, the lone-mark property on Peilin's grids
`pg (k-1)`, `pg (ℓ-1)`, and the pair's two slope bounds.  A `OnePoleData k ℓ` gives
`F, G : K[X]` over the complex algebraic numbers, the matching condition as a bound on the
cardinality of `xorZeros`, and the two degree bounds of Appendix A.  Three things have to
happen in between, and this file does exactly those three:

* **the grid.**  Appendix A's marked set is the step-1 grid `{0, …, k-1}` of `-F-1`;
  Appendix D's is `pg A t = 2t - A`.  The affine change `q ↦ C 2 * q - C A` carries one to
  the other and leaves the degree alone (`marksP_pg_affine`, `natDegree_affine`).
* **the field.**  `OnePoleData` lives over `K` and `wired_{k}_{l}` over `ℂ`.  `K` is
  algebraically closed, so `q - C v` splits there and every complex solution of `q = v` is
  the image of one over `K` (`exists_preimage_eval`); `cxHom` is injective, so a mark that
  is missing over `K` stays missing over `ℂ`.  Hence a lone mark over `K` — which is what
  `D.matching` says — gives a lone mark over `ℂ`.
* **the bounds.**  `hlo`/`hhi` are *not* given by the coverage layer.  They are conditions
  (1) and (3) of Appendix A, read off a `OnePoleData`: `lower_degree_bound`,
  `strict_degree_bound`, and — for the pairs whose left end is `1`, where the bound is
  strict — `not_equal_degree` together with `deg_le`.

The slope is `ρ = p/q` with `q = deg F` **first**: `f` is always the `k`-side.  Swapping
`f` and `g` states the theorem about `1/ρ` and nothing complains, so `onePole_wired` fixes
the order once and every pair inherits it.

Nothing here mentions a certificate: `onePole_wired` takes the pair's wired exit as a
hypothesis, so each pair's wrapper stays parameterized over its records'
`RankExcl`/`SmallIdExcl` exactly as `wired_{k}_{l}` is.
-/
import JSP773.OnePoleStrict
import JSP773.DPeilin
import JSP773.DUnequal

noncomputable section

namespace JSP773.DUnSeal

open Polynomial JSP773.DSec1
open OAI.NumberTheory.Vojta.Unbounded.Four

/-! ### The affine grid change

`DUnequal.lean` already has it in general (`DUn.marksP_affine`); these two lines are that
lemma at `xs = pg A`, `a = 2`, `b = -A`, in the membership form the proof below uses.
-/

section Grid

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

lemma natDegree_affine (p : 𝕜[X]) (A : ℕ) :
    (C 2 * p - C (A : 𝕜)).natDegree = p.natDegree :=
  DUn.natDegree_two_mul_sub _

/-- `2 q - A` takes the grid value `pg A i = 2i - A` exactly where `q` takes the value `i`. -/
lemma mem_marksP_affine {p : 𝕜[X]} (hp : 1 ≤ p.natDegree) (A n : ℕ) {τ : 𝕜} :
    τ ∈ marksP (pg A) (C 2 * p - C (A : 𝕜)) n ↔ ∃ i < n, p.eval τ = (i : 𝕜) := by
  have hsub : C (2 : 𝕜) * p - C (A : 𝕜) = C (2 : 𝕜) * p + C (-(A : 𝕜)) := by
    rw [map_neg]; ring
  rw [hsub, DUn.marksP_affine (two_ne_zero) hp (ys := fun i : ℕ => (i : 𝕜))
    (fun i _ => by simp only [pg]; ring)]
  exact mem_marksP hp

end Grid

/-! ### `K → ℂ` -/

lemma cxHom_injective : Function.Injective cxHom := cxHom.injective

lemma natDegree_map_cx (q : K[X]) : (q.map cxHom).natDegree = q.natDegree :=
  natDegree_map_eq_of_injective cxHom_injective q

lemma eval_map_cx (q : K[X]) (σ : K) : (q.map cxHom).eval (cxHom σ) = cxHom (q.eval σ) :=
  Polynomial.eval_map_apply cxHom σ

/-- `K` is algebraically closed, so `q - C v` splits there and every complex solution of
`q = v` is the image of one over `K`. -/
lemma exists_preimage_eval {q : K[X]} (hq : 1 ≤ q.natDegree) {τ : ℂ} {v : K}
    (hτ : (q.map cxHom).eval τ = cxHom v) : ∃ σ : K, cxHom σ = τ ∧ q.eval σ = v := by
  have hqv : q - C v ≠ 0 := by
    intro h
    have hd : (q - C v).natDegree = q.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at hd
    omega
  have hroot : ((q - C v).map cxHom).IsRoot τ := by
    simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C]
    rw [hτ, sub_self]
  obtain ⟨σ, hσ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits (q - C v)).mem_range_of_isRoot hqv
    hroot)
  subst hσ
  refine ⟨σ, rfl, ?_⟩
  exact cxHom_injective ((eval_map_cx q σ).symm.trans hτ)

/-- A complex mark of the image is the image of a mark over `K`, with the same level. -/
lemma exists_preimage_mark {q : K[X]} (hq : 1 ≤ q.natDegree) {n : ℕ} {τ : ℂ}
    (h : ∃ i < n, (q.map cxHom).eval τ = (i : ℂ)) :
    ∃ σ : K, cxHom σ = τ ∧ ∃ i < n, q.eval σ = (i : K) := by
  obtain ⟨i, hi, hev⟩ := h
  have hev' : (q.map cxHom).eval τ = cxHom (i : K) := by rw [hev]; simp
  obtain ⟨σ, hσ, hqσ⟩ := exists_preimage_eval hq hev'
  exact ⟨σ, hσ, i, hi, hqσ⟩

/-- Marks are preserved in the other direction too, so a non-mark stays a non-mark. -/
lemma mark_map_of_mark {q : K[X]} {n : ℕ} {σ : K} (h : ∃ i < n, q.eval σ = (i : K)) :
    ∃ i < n, (q.map cxHom).eval (cxHom σ) = (i : ℂ) := by
  obtain ⟨i, hi, hev⟩ := h
  exact ⟨i, hi, by rw [eval_map_cx, hev]; simp⟩

/-! ### The closing lemma -/

/-- **From a pair's wired exit to `IsEmpty (OnePoleData k ℓ)`.**

`W` is `wired_{k}_{l}` with its two slope bounds replaced by the three facts a
`OnePoleData` actually supplies: `deg F < deg G` (condition (1) together with
`not_equal_degree`), `(k-1) deg F ≤ ℓ deg G` (condition (1)) and `(ℓ-1) deg G < k deg F`
(condition (3)).  Each pair's own `hlo`/`hhi` is a numeral consequence of those three, so
every wrapper discharges them by `omega`.

`A + 1 = k` and `B + 1 = ℓ` keep the grids as the literals the generator writes. -/
theorem onePole_wired {k ℓ A B : ℕ} (hA : A + 1 = k) (hB : B + 1 = ℓ)
    (hℓ : 3 ≤ ℓ) (hkl : ℓ < k)
    (W : ∀ (f g : ℂ[X]), 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ (tstar : ℂ),
      (∀ τ, (τ ∈ marksP (pg A) f k ∧ τ ∉ marksP (pg B) g ℓ) ∨
            (τ ∈ marksP (pg B) g ℓ ∧ τ ∉ marksP (pg A) f k) → τ = tstar) →
      ((f.natDegree : ℤ) < (g.natDegree : ℤ)) →
      (((k : ℤ) - 1) * (f.natDegree : ℤ) ≤ (g.natDegree : ℤ) * (ℓ : ℤ)) →
      ((g.natDegree : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * (f.natDegree : ℤ)) → False) :
    IsEmpty (OnePoleData k ℓ) := by
  classical
  refine ⟨fun D => ?_⟩
  -- Appendix A's two polynomials over `K`
  set FA : K[X] := -(D.F + C 1) with hFAdef
  set GA : K[X] := -(D.G + C 1) with hGAdef
  have hdF : FA.natDegree = D.F.natDegree := natDegree_neg_add_one D.F
  have hdG : GA.natDegree = D.G.natDegree := natDegree_neg_add_one D.G
  have hGle : 1 ≤ D.G.natDegree := D.degF_pos.trans D.deg_le
  have hF1 : 1 ≤ FA.natDegree := by rw [hdF]; exact D.degF_pos
  have hG1 : 1 ≤ GA.natDegree := by rw [hdG]; exact hGle
  have hevF : ∀ τ : K, FA.eval τ = -(D.F.eval τ) - 1 := by
    intro τ; rw [hFAdef]; simp; ring
  have hevG : ∀ τ : K, GA.eval τ = -(D.G.eval τ) - 1 := by
    intro τ; rw [hGAdef]; simp; ring
  -- the vanishing of `numPoly` is membership in the step-1 marked set
  have hzF : ∀ σ : K, (numPoly k 0 0 D.F).eval σ = 0 ↔ ∃ i < k, FA.eval σ = (i : K) := by
    intro σ
    rw [numPoly_zero_iff]
    simp only [Fibre.inG, hevF σ]
  have hzG : ∀ σ : K, (numPoly ℓ 0 0 D.G).eval σ = 0 ↔ ∃ j < ℓ, GA.eval σ = (j : K) := by
    intro σ
    rw [numPoly_zero_iff]
    simp only [Fibre.inG, hevG σ]
  -- their images over `ℂ`, on Peilin's grids
  have hFm : 1 ≤ (FA.map cxHom).natDegree := by rw [natDegree_map_cx]; exact hF1
  have hGm : 1 ≤ (GA.map cxHom).natDegree := by rw [natDegree_map_cx]; exact hG1
  set f : ℂ[X] := C 2 * FA.map cxHom - C ((A : ℕ) : ℂ) with hfdef
  set g : ℂ[X] := C 2 * GA.map cxHom - C ((B : ℕ) : ℂ) with hgdef
  have hfdeg : f.natDegree = D.F.natDegree := by
    rw [hfdef, natDegree_affine, natDegree_map_cx, hdF]
  have hgdeg : g.natDegree = D.G.natDegree := by
    rw [hgdef, natDegree_affine, natDegree_map_cx, hdG]
  have hf1 : 1 ≤ f.natDegree := by rw [hfdeg]; exact D.degF_pos
  have hg1 : 1 ≤ g.natDegree := by rw [hgdeg]; exact hGle
  have hmemf : ∀ τ : ℂ, τ ∈ marksP (pg A) f k ↔ ∃ i < k, (FA.map cxHom).eval τ = (i : ℂ) :=
    fun τ => mem_marksP_affine hFm A k
  have hmemg : ∀ τ : ℂ, τ ∈ marksP (pg B) g ℓ ↔ ∃ j < ℓ, (GA.map cxHom).eval τ = (j : ℂ) :=
    fun τ => mem_marksP_affine hGm B ℓ
  -- a lone mark over `ℂ`: pull the bad point back to `K`, where `D.matching` bounds them
  have hpull : ∀ τ : ℂ, ((τ ∈ marksP (pg A) f k ∧ τ ∉ marksP (pg B) g ℓ) ∨
      (τ ∈ marksP (pg B) g ℓ ∧ τ ∉ marksP (pg A) f k)) →
      ∃ σ : K, cxHom σ = τ ∧
        σ ∈ xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G) := by
    intro τ hτ
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨σ, hσ, hmark⟩ := exists_preimage_mark hF1 ((hmemf τ).mp h1)
      refine ⟨σ, hσ, Or.inl ⟨(hzF σ).mpr hmark, ?_⟩⟩
      intro hcon
      exact h2 ((hmemg τ).mpr (hσ ▸ mark_map_of_mark ((hzG σ).mp hcon)))
    · obtain ⟨σ, hσ, hmark⟩ := exists_preimage_mark hG1 ((hmemg τ).mp h1)
      refine ⟨σ, hσ, Or.inr ⟨?_, (hzG σ).mpr hmark⟩⟩
      intro hcon
      exact h2 ((hmemf τ).mpr (hσ ▸ mark_map_of_mark ((hzF σ).mp hcon)))
  have huniq : ∀ σ₁ ∈ xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G),
      ∀ σ₂ ∈ xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G), σ₁ = σ₂ :=
    (Set.ncard_le_one D.matching.1).mp D.matching.2
  have hlone : ∃ tstar : ℂ, ∀ τ : ℂ,
      ((τ ∈ marksP (pg A) f k ∧ τ ∉ marksP (pg B) g ℓ) ∨
        (τ ∈ marksP (pg B) g ℓ ∧ τ ∉ marksP (pg A) f k)) → τ = tstar := by
    by_cases hex : ∃ τ : ℂ, ((τ ∈ marksP (pg A) f k ∧ τ ∉ marksP (pg B) g ℓ) ∨
        (τ ∈ marksP (pg B) g ℓ ∧ τ ∉ marksP (pg A) f k))
    · obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨t₀, fun τ hτ => ?_⟩
      obtain ⟨σ, hσ, hmem⟩ := hpull τ hτ
      obtain ⟨σ₀, hσ₀, hmem₀⟩ := hpull t₀ ht₀
      rw [← hσ, ← hσ₀, huniq σ hmem σ₀ hmem₀]
    · exact ⟨0, fun τ hτ => absurd ⟨τ, hτ⟩ hex⟩
  obtain ⟨tstar, hlone⟩ := hlone
  -- the three bounds of Appendix A
  have hlow : (k - 1) * D.F.natDegree ≤ ℓ * D.G.natDegree := D.lower_degree_bound
  have hhigh : (ℓ - 1) * D.G.natDegree < k * D.F.natDegree := D.strict_degree_bound hℓ hkl
  have hne : D.F.natDegree ≠ D.G.natDegree := fun h => D.not_equal_degree hℓ hkl.le h
  have hlt : D.F.natDegree < D.G.natDegree := lt_of_le_of_ne D.deg_le hne
  refine W f g hf1 hg1 tstar hlone ?_ ?_ ?_
  · rw [hfdeg, hgdeg]; exact_mod_cast hlt
  · rw [hfdeg, hgdeg]
    have h1 : (((k - 1) * D.F.natDegree : ℕ) : ℤ) ≤ ((ℓ * D.G.natDegree : ℕ) : ℤ) := by
      exact_mod_cast hlow
    have hk1 : 1 ≤ k := by omega
    push_cast [Nat.cast_sub hk1] at h1
    linarith [h1]
  · rw [hfdeg, hgdeg]
    have h2 : (((ℓ - 1) * D.G.natDegree : ℕ) : ℤ) < ((k * D.F.natDegree : ℕ) : ℤ) := by
      exact_mod_cast hhigh
    have hl1 : 1 ≤ ℓ := by omega
    push_cast [Nat.cast_sub hl1] at h2
    linarith [h2]

end JSP773.DUnSeal
