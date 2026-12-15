import JSP773.EqBATrace
import JSP773.StrictBound

/-!
# Appendix A, shared core: the two-pole marked set and the Multiset ⇄ Finset bridge

This is the layer the trace agent's report says M2/M3 still need on top of
`JSP773/EqBATrace.lean`: `LTr.htr` / `LTr.tr` sum over the *Multiset* fibre `LTr.fib F m x`
(`2m` points with multiplicity), while the counting of plan_A §8.2 (`Sys.hlevel`, `Sys.hglevel`)
sums over the marked *Finset* filtered by level.  The two agree exactly when the fibre is
unramified, and unramifiedness is `Δ_F ≠ 0` at the point — `LTr.ram_pencil` is what makes that
level-independent.

Contents, with the plan_A step each serves:

| declaration | plan_A step |
|---|---|
| `tgrid`, `tmarks`, `tgrid_eq_prod_Icc` | §2.1(a); `tgrid F k m` is `numPoly k 0 m F` with the grid written over `range k` (level `a+1`) |
| `mult_prod` | bookkeeping for `rootMultiplicity` of a `Finset.prod` |
| `mult_ram_pencil` | **§8.3(iv), `ord_t Δ_F = e - 1`**, re-derived publicly (`EqBAM4.lean` has it privately) |
| `mult_tgrid` | §2.1(c), the multiplicity of `Φ_k` at a point of `𝔾_m` |
| `sum_rootMultiplicity_eq` | §2.1(c), "`Σ_E ord Δ_G = 2n = deg Δ_G`, so `Δ_G` has no other zero" |
| `fib_nodup_of_ram_ne` | §2.1(b), `f` is unramified at a marked point of the extremal configuration |
| `msum_eq_sum_filter`, `htr_eq_sum_filter` | **the Multiset → Finset bridge with multiplicities** |
| `sum_mult_level_eq` | §8.2 `Sys.hglevel`: the `g`-fibre weight `Σ q = 2n` |

Everything is over a generic field; no `cx`, no `K`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqBA2

open Polynomial Finset JSP773.EqB

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

/-! ### The grid polynomial and the marked set -/

/-- `Φ_k = ∏_{a<k} (F + (a+1)·X^m)`, i.e. the cloud's `numPoly k 0 m F` with the grid indexed by
`range k` (plan_A §2.1(a); `TwoPoleData.matching` uses `Icc 1 k`, see `tgrid_eq_prod_Icc`). -/
def tgrid (F : 𝕜[X]) (k m : ℕ) : 𝕜[X] := ∏ a ∈ range k, LTr.pencil F m ((a + 1 : ℕ) : 𝕜)

/-- The marked points: the roots of `Φ_k`. -/
def tmarks (F : 𝕜[X]) (k m : ℕ) : Finset 𝕜 := (tgrid F k m).roots.toFinset

lemma tgrid_eq_prod_Icc (F : 𝕜[X]) (k m : ℕ) :
    tgrid F k m = ∏ i ∈ Finset.Icc 1 k, LTr.pencil F m ((i : ℕ) : 𝕜) := by
  have himg : Finset.Icc 1 k = (range k).image (fun a => a + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [tgrid, himg, Finset.prod_image (fun a _ b _ h => by omega)]

lemma tgrid_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (k : ℕ) :
    tgrid F k m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => LTr.pencil_ne_zero hm hF _

lemma eval_tgrid (F : 𝕜[X]) (k m : ℕ) (t : 𝕜) :
    (tgrid F k m).eval t = ∏ a ∈ range k, (F.eval t + ((a + 1 : ℕ) : 𝕜) * t ^ m) := by
  rw [tgrid, eval_prod]
  exact Finset.prod_congr rfl fun a _ => LTr.eval_pencil _ _

lemma tgrid_eval_zero_ne {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (k : ℕ) :
    (tgrid F k m).eval 0 ≠ 0 := by
  rw [eval_tgrid]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  rw [zero_pow (by omega), mul_zero, add_zero]
  exact h0

lemma zero_notMem_tmarks {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) (k : ℕ) : (0 : 𝕜) ∉ tmarks F k m := by
  rw [tmarks, Multiset.mem_toFinset, mem_roots (tgrid_ne_zero hm hF k)]
  exact fun h => tgrid_eval_zero_ne hm h0 k h

lemma mem_tmarks {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ tmarks F k m ↔ ∃ a < k, (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 := by
  rw [tmarks, Multiset.mem_toFinset, mem_roots (tgrid_ne_zero hm hF k), IsRoot, tgrid, eval_prod,
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, mem_range.mp ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, mem_range.mpr ha, h⟩

/-! ### Multiplicities -/

/-- `rootMultiplicity` is additive along a `Finset.prod` of nonzero factors. -/
lemma mult_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {p : ι → 𝕜[X]}
    (hp : ∀ i ∈ s, p i ≠ 0) (t : 𝕜) :
    rootMultiplicity t (∏ i ∈ s, p i) = ∑ i ∈ s, rootMultiplicity t (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hps : ∀ i ∈ s, p i ≠ 0 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hpa : p a ≠ 0 := hp a (Finset.mem_insert_self a s)
    have hprod : (∏ i ∈ s, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hps
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul (mul_ne_zero hpa hprod),
      ih hps]

/-- **plan_A §8.3(iv): `ord_t Δ_F = e - 1`.**  If `t ≠ 0` is a root of the pencil member `A_x` of
multiplicity `e ≥ 1`, then `Δ_F = X·A_x' - m·A_x` vanishes at `t` to order exactly `e - 1`.
(`EqBAM4.lean` proves a private version; this is the public one, in the `LTr` language.) -/
theorem mult_ram_pencil {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {x t : 𝕜}
    (ht : t ≠ 0) (hroot : (LTr.pencil F m x).eval t = 0) :
    rootMultiplicity t (LTr.ram F m) + 1 = rootMultiplicity t (LTr.pencil F m x) := by
  set A : 𝕜[X] := LTr.pencil F m x with hA
  have hAne : A ≠ 0 := LTr.pencil_ne_zero hm hF x
  have hAroot : A.IsRoot t := hroot
  have hpos : 0 < rootMultiplicity t A := (rootMultiplicity_pos hAne).mpr hAroot
  obtain ⟨d, hd⟩ : ∃ d, rootMultiplicity t A = d + 1 := ⟨rootMultiplicity t A - 1, by omega⟩
  obtain ⟨u, hu, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hAne t
  rw [hd] at hu
  have hut : u.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  -- `X·A' - m·A = (X - t)^d · V`, with `V(t) = (d+1)·t·u(t) ≠ 0`
  set V : 𝕜[X] := C ((d : 𝕜) + 1) * X * u + (X - C t) * (X * derivative u - C (m : 𝕜) * u) with hV
  have hfac : LTr.ram F m = (X - C t) ^ d * V := by
    rw [← LTr.ram_pencil (F := F) (m := m) hm x, ← hA, hu, hV]
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hVt : V.eval t ≠ 0 := by
    have hd1 : ((d : 𝕜) + 1) ≠ 0 := by
      have : ((d : 𝕜) + 1) = ((d + 1 : ℕ) : 𝕜) := by push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hV]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero hd1 ht) hut
  have hVne : V ≠ 0 := fun h => hVt (by rw [h]; simp)
  rw [hfac, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero t)) hVne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero (by simpa [IsRoot] using hVt), add_zero,
    hd]

/-- **plan_A §2.1(c).**  Away from `0`, the multiplicity of `Φ_k` at `t` is `1 + ord_t Δ_F` if `t`
is marked and `0` otherwise: only one level of the pencil can vanish at `t`. -/
theorem mult_tgrid {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (k : ℕ) {t : 𝕜}
    (ht : t ≠ 0) :
    rootMultiplicity t (tgrid F k m)
      = if t ∈ tmarks F k m then rootMultiplicity t (LTr.ram F m) + 1 else 0 := by
  classical
  rw [tgrid, mult_prod (fun a _ => LTr.pencil_ne_zero hm hF _)]
  have huniq : ∀ a b : ℕ, (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 →
      (LTr.pencil F m ((b + 1 : ℕ) : 𝕜)).eval t = 0 → a = b := by
    intro a b hae hbe
    rw [LTr.eval_pencil] at hae hbe
    have htm : (t : 𝕜) ^ m ≠ 0 := pow_ne_zero _ ht
    have key : (((a + 1 : ℕ) : 𝕜) - ((b + 1 : ℕ) : 𝕜)) * t ^ m = 0 := by
      linear_combination hae - hbe
    rcases mul_eq_zero.mp key with h | h
    · have hc : ((a + 1 : ℕ) : 𝕜) = ((b + 1 : ℕ) : 𝕜) := sub_eq_zero.mp h
      have := Nat.cast_injective hc
      omega
    · exact absurd h htm
  split_ifs with hmem
  · obtain ⟨a₀, ha₀, he₀⟩ := (mem_tmarks hm hF).mp hmem
    rw [Finset.sum_eq_single a₀]
    · exact (mult_ram_pencil hm hF ht he₀).symm
    · intro b _ hb
      refine rootMultiplicity_eq_zero ?_
      intro hbe
      exact hb (huniq b a₀ hbe he₀)
    · intro h; exact absurd (mem_range.mpr ha₀) h
  · refine Finset.sum_eq_zero fun a ha => ?_
    refine rootMultiplicity_eq_zero ?_
    intro hae
    exact hmem ((mem_tmarks hm hF).mpr ⟨a, mem_range.mp ha, hae⟩)

/-- **plan_A §2.1(c).**  If a finite set carries all the roots of `p`, the multiplicities add up to
`deg p`.  (`Σ_E ord Δ_G = 2n = deg Δ_G` forces `Δ_G` to have no zero off `E`.) -/
theorem sum_rootMultiplicity_eq {p : 𝕜[X]} (hp : p ≠ 0) (T : Finset 𝕜)
    (hT : p.roots.toFinset ⊆ T) : ∑ t ∈ T, rootMultiplicity t p = p.natDegree := by
  classical
  have h1 : ∑ t ∈ T, rootMultiplicity t p = ∑ t ∈ T, p.roots.count t :=
    Finset.sum_congr rfl fun t _ => (count_roots _).symm
  have h2 : ∑ t ∈ p.roots.toFinset, p.roots.count t = Multiset.card p.roots :=
    Multiset.toFinset_sum_count_eq _
  have h3 : ∑ t ∈ T, p.roots.count t = ∑ t ∈ p.roots.toFinset, p.roots.count t := by
    refine (Finset.sum_subset hT fun t _ htn => ?_).symm
    rw [Multiset.count_eq_zero]
    exact fun h => htn (Multiset.mem_toFinset.mpr h)
  rw [h1, h3, h2, IsAlgClosed.card_roots_eq_natDegree]

/-! ### The Multiset ⇄ Finset bridge -/

/-- The fibre is multiplicity-free exactly when `Δ_F` does not vanish on it (plan_A §2.1(b): in the
extremal configuration `f` is unramified at every marked point). -/
theorem fib_nodup_of_ram_ne {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {x : 𝕜} (hram : ∀ t ∈ LTr.fib F m x, (LTr.ram F m).eval t ≠ 0) :
    (LTr.fib F m x).Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro t
  rw [LTr.fib, count_roots]
  by_cases hmem : t ∈ LTr.fib F m x
  · have ht0 := LTr.ne_zero_of_mem_fib hm hF h0 hmem
    have hroot : (LTr.pencil F m x).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hF x)).mp hmem
    have h := mult_ram_pencil hm hF ht0 hroot
    have hz : rootMultiplicity t (LTr.ram F m) = 0 :=
      rootMultiplicity_eq_zero (by simpa [IsRoot] using hram t hmem)
    rw [hz] at h
    omega
  · have : rootMultiplicity t (LTr.pencil F m x) = 0 := by
      refine rootMultiplicity_eq_zero ?_
      intro hr
      exact hmem ((mem_roots (LTr.pencil_ne_zero hm hF x)).mpr hr)
    omega

/-- **The bridge.**  A sum over the Multiset fibre is a sum over the marked `Finset` filtered by
level, as soon as the filter picks out exactly the fibre and the fibre is multiplicity-free. -/
theorem msum_eq_sum_filter {M : Type*} [AddCommMonoid M] {F : 𝕜[X]} {m : ℕ} {x : 𝕜}
    {E : Finset 𝕜} {P : 𝕜 → Prop} [DecidablePred P] (φ : 𝕜 → M)
    (hnd : (LTr.fib F m x).Nodup)
    (hmem : ∀ t : 𝕜, (t ∈ E ∧ P t) ↔ t ∈ LTr.fib F m x) :
    ∑ t ∈ E.filter P, φ t = ((LTr.fib F m x).map φ).sum := by
  classical
  have hset : E.filter P = (LTr.fib F m x).toFinset := by
    ext t
    rw [mem_filter, Multiset.mem_toFinset]
    exact hmem t
  rw [hset, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

/-- The same bridge for the power sums `LTr.htr` that `hsum_one` / `hsum_two` compute. -/
theorem htr_eq_sum_filter {F : 𝕜[X]} {m : ℕ} {c x : 𝕜} {h : ℕ} {E : Finset 𝕜} {P : 𝕜 → Prop}
    [DecidablePred P] (hnd : (LTr.fib F m x).Nodup)
    (hmem : ∀ t : 𝕜, (t ∈ E ∧ P t) ↔ t ∈ LTr.fib F m x) :
    ∑ t ∈ E.filter P, LTr.hval c F m t ^ h = LTr.htr c F m h x :=
  msum_eq_sum_filter (fun t => LTr.hval c F m t ^ h) hnd hmem

/-- The cardinality version: a multiplicity-free fibre contributes exactly `2m` marked points,
which is `Sys.hlevel` with `M = 2m`. -/
theorem card_filter_eq {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {x : 𝕜}
    {E : Finset 𝕜} {P : 𝕜 → Prop} [DecidablePred P] (hnd : (LTr.fib F m x).Nodup)
    (hmem : ∀ t : 𝕜, (t ∈ E ∧ P t) ↔ t ∈ LTr.fib F m x) :
    (E.filter P).card = 2 * m := by
  classical
  have h := msum_eq_sum_filter (M := ℕ) (F := F) (m := m) (x := x) (E := E) (P := P)
    (fun _ => 1) hnd hmem
  simpa [Multiset.map_const', Multiset.sum_replicate, LTr.fib_card hm hF] using h

/-- **`Sys.hglevel` with multiplicities.**  Summing the local degrees of the `g`-pencil over the
marked points of one `g`-level gives `deg = 2n` — the exact two-pole count of plan_A §2.1(c)
("`Σ(q-1) = 2nℓ - |E| = 2n = deg Δ_G`"). -/
theorem sum_mult_level_eq {G : 𝕜[X]} {n : ℕ} (hn : 1 ≤ n) (hG : G.natDegree = 2 * n) (y : 𝕜)
    {E : Finset 𝕜} {P : 𝕜 → Prop} [DecidablePred P]
    (hsub : (LTr.pencil G n y).roots.toFinset ⊆ E.filter P) :
    ∑ t ∈ E.filter P, rootMultiplicity t (LTr.pencil G n y) = 2 * n := by
  rw [sum_rootMultiplicity_eq (LTr.pencil_ne_zero hn hG y) _ hsub, LTr.pencil_natDegree hn hG]

end JSP773.EqBA2
