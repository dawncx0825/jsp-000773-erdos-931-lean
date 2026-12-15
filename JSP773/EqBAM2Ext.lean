import JSP773.EqBAM2CoreVal
import JSP773.EqBAM2Eq

/-!
# Appendix A, two poles: assembling the extremal configuration into a `Sys` / `Tr`

This is step (a)/(b) of plan_A §2.1 for the two-pole pencil, over a generic field: from

  `deg F = 2m`, `deg G = 2n`, `F(0) ≠ 0`, `G(0) ≠ 0`, the exact matching of marked sets, and the
  negation `k·m ≤ (ℓ-1)·n` of the degree bound,

build the combinatorial `Sys` of `JSP773/EqBAM2Core.lean` together with its analytic input `Tr`,
and derive `False` from `Sys.false_of_lt` (`ℓ < k`) or `Sys.false_equal` (`ℓ = k`).

## The counting (plan_A §2.1(b))

With `E = tmarks F k m` the marked set and `Δ = LTr.ram` the shared ramification numerator,
`EqBAM2CoreMark.mult_tgrid` turns the two degree identities into

  `2mk = |E| + ∑_E ord Δ_F`,   `2nℓ = |E| + ∑_E ord Δ_G`,

and `∑_E ord Δ ≤ deg Δ ≤ 2m` resp. `2n`.  Hence `2n(ℓ-1) ≤ |E| ≤ 2mk`, which the negated goal
squeezes to equality.  Equality on the `F`-side says `ord_t Δ_F = 0` at every marked point, i.e.
`f` is unramified there (`TExtremal.simple`, `fib_nodup_of_ram_ne`, and `hsimple` for
`local_value`); equality on the `G`-side says `Δ_G` has no zero off `E` (`TExtremal.crit`).  M4
(`EqBAM4.twoPole_lower_degree_bound`) is the inequality half of the same count, but its lemmas are
`private` and only the *equality* consequences are usable here, so the count is redone.

## `κ₀ ∈ ℚ` (step (b), the piece nobody had written)

`LTr.hsum_two` gives `S₂(x) = u + v·x + 2m³c'²·x²` with `u, v, 2m³c'² : 𝕜`; `EqBAM2CoreCx.kappa_pos`
needs the leading coefficient as a *rational* `κ` with `(κ : 𝕜) = 2m³c'²`.  The bridge is that `S₂`
is rational *on the grid*: `Sys.S2 a : ℚ` and `((Sys.S2 a : ℚ) : 𝕜) = htr c' F m 2 (a+1)`
(`hval_eq_rv` + `Strict.dP_cast` + `htr_eq_sum_filter`).  Three grid points suffice, and `k ≥ 3`
guarantees they exist:

  `κ := (S₂(0) - 2·S₂(1) + S₂(2)) / 2`   — the second difference, a rational number by construction,

and `(κ : 𝕜) = 2m³c'²` because `S₂` is that quadratic at `x = 1, 2, 3`.  The same three-point idea
makes `Tr.conv` an **equality** (a quadratic equals its endpoint interpolation minus
`κ·a·(k-1-a)`), so no convexity estimate is needed at all.

Realness is *not* available over a generic field; it enters only through `κ > 0`, which is taken as
the hypothesis `hpos` here and discharged over `K` in `JSP773/EqBAM2.lean` (plan_A §8.3(i): the
realness of `c` is the one and only use of `realF`/`realG` in Appendix A).  `c' = (-1)^(k+ℓ)·c` and
`c'² = c²`, so `hpos` may be stated for `c` itself.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqBA2

open Polynomial Finset JSP773.EqB

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

/-! ### The level of a marked point -/

/-- Only one member of the pencil can vanish at a point of `𝔾_m`. -/
lemma pencil_level_unique {F : 𝕜[X]} {m : ℕ} {t : 𝕜} (ht : t ≠ 0) {a b : ℕ}
    (ha : (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0)
    (hb : (LTr.pencil F m ((b + 1 : ℕ) : 𝕜)).eval t = 0) : a = b := by
  rw [LTr.eval_pencil] at ha hb
  have htm : (t : 𝕜) ^ m ≠ 0 := pow_ne_zero _ ht
  have key : (((a + 1 : ℕ) : 𝕜) - ((b + 1 : ℕ) : 𝕜)) * t ^ m = 0 := by linear_combination ha - hb
  rcases mul_eq_zero.mp key with h | h
  · have hc : ((a + 1 : ℕ) : 𝕜) = ((b + 1 : ℕ) : 𝕜) := sub_eq_zero.mp h
    have := Nat.cast_injective (R := 𝕜) hc
    omega
  · exact absurd h htm

/-- The `0`-based level of a marked point (`Sys.idx` / `Sys.jdx`): the unique `a < k` with
`A_{a+1}(t) = 0`.  Written as a sum so that no choice is needed. -/
def tlevel (F : 𝕜[X]) (k m : ℕ) (t : 𝕜) : ℕ :=
  ∑ a ∈ range k, if (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 then a else 0

lemma tlevel_eq {F : 𝕜[X]} {k m : ℕ} {t : 𝕜} (ht : t ≠ 0) {a : ℕ} (ha : a < k)
    (hea : (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0) : tlevel F k m t = a := by
  classical
  rw [tlevel,
    Finset.sum_eq_single a
      (fun b _ hba => by rw [if_neg (fun hbe => hba (pencil_level_unique ht hbe hea))])
      (fun hmem => absurd (mem_range.mpr ha) hmem)]
  exact if_pos hea

lemma tlevel_spec {F : 𝕜[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {t : 𝕜}
    (ht : t ≠ 0) (htm : t ∈ tmarks F k m) :
    tlevel F k m t < k ∧ (LTr.pencil F m ((tlevel F k m t + 1 : ℕ) : 𝕜)).eval t = 0 := by
  obtain ⟨a, ha, hea⟩ := (mem_tmarks hm hF).mp htm
  rw [tlevel_eq ht ha hea]
  exact ⟨ha, hea⟩

/-- The marked points of one level are exactly the fibre at that level. -/
lemma mem_level_iff {F : 𝕜[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {a : ℕ} (ha : a < k) (t : 𝕜) :
    (t ∈ tmarks F k m ∧ tlevel F k m t = a) ↔ t ∈ LTr.fib F m ((a + 1 : ℕ) : 𝕜) := by
  constructor
  · rintro ⟨htm, hl⟩
    have ht : t ≠ 0 := fun h => zero_notMem_tmarks hm hF h0 k (h ▸ htm)
    obtain ⟨-, he⟩ := tlevel_spec hm hF ht htm
    rw [hl] at he
    exact (mem_roots (LTr.pencil_ne_zero hm hF _)).mpr he
  · intro hfib
    have ht : t ≠ 0 := LTr.ne_zero_of_mem_fib hm hF h0 hfib
    have he : (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hF _)).mp hfib
    exact ⟨(mem_tmarks hm hF).mpr ⟨a, ha, he⟩, tlevel_eq ht ha he⟩

/-! ### Two bookkeeping lemmas -/

/-- The multiplicities of `p` over any finite set add up to at most `deg p`. -/
lemma sum_mult_le {p : 𝕜[X]} (T : Finset 𝕜) :
    ∑ t ∈ T, rootMultiplicity t p ≤ p.natDegree := by
  calc ∑ t ∈ T, rootMultiplicity t p = ∑ t ∈ T, p.roots.count t :=
        Finset.sum_congr rfl fun t _ => (count_roots _).symm
    _ ≤ Multiset.card p.roots := Fibre.sum_count_le _ _
    _ ≤ p.natDegree := card_roots' _

private lemma rat_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (((∑ i ∈ s, f i : ℚ)) : 𝕜) = ∑ i ∈ s, ((f i : ℚ) : 𝕜) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Rat.cast_add, ih]

private lemma neg_one_pow_sq (e : ℕ) : ((-1 : 𝕜) ^ e) ^ 2 = 1 := by
  rw [sq, ← mul_pow]
  norm_num

/-! ### The main generic statement -/

/-- **Appendix A for two poles, generic form.**  Under the exact matching of marked sets, the
negation `k·m ≤ (ℓ-1)·n` of the strict degree bound is contradictory.  `hpos` is the realness
input, isolated: it says that the constant `c` of the extremal identity (pinned down by its value
at `0`) makes the leading coefficient `2m³c²` of `S₂` a *positive* rational. -/
theorem twoPole_false_generic {F G : 𝕜[X]} {k ℓ m n : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hcon : k * m ≤ (ℓ - 1) * n)
    (hpos : ∀ (c : 𝕜) (κ : ℚ), c ≠ 0 →
      c * (F.eval 0 ^ k * (-(n : 𝕜) * G.eval 0)) = G.eval 0 ^ ℓ →
      (κ : 𝕜) = 2 * (m : 𝕜) ^ 3 * c ^ 2 → 0 < κ) :
    False := by
  classical
  have hk3 : 3 ≤ k := le_trans hℓ hk
  -- ## the two grid polynomials
  have hΦne : tgrid F k m ≠ 0 := tgrid_ne_zero hm hF k
  have hΨne : tgrid G ℓ n ≠ 0 := tgrid_ne_zero hn hG ℓ
  have hzF : (0 : 𝕜) ∉ tmarks F k m := zero_notMem_tmarks hm hF hF0 k
  have hne0 : ∀ t ∈ tmarks F k m, t ≠ 0 := fun t ht h => hzF (h ▸ ht)
  have heval : ∀ (P : 𝕜[X]) (K' M' : ℕ) (t : 𝕜), (tgrid P K' M').eval t
      = ∏ i ∈ Finset.Icc 1 K', (P.eval t + (i : 𝕜) * t ^ M') := by
    intro P K' M' t
    rw [tgrid_eq_prod_Icc, eval_prod]
    exact Finset.prod_congr rfl fun i _ => LTr.eval_pencil _ _
  -- ## the marked sets coincide
  have hmarks : tmarks G ℓ n = tmarks F k m := by
    ext t
    rw [tmarks, tmarks, Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hΨne,
      mem_roots hΦne, IsRoot, IsRoot]
    by_cases ht : t = 0
    · subst ht
      constructor
      · intro h; exact absurd h (tgrid_eval_zero_ne hn hG0 ℓ)
      · intro h; exact absurd h (tgrid_eval_zero_ne hm hF0 k)
    · rw [heval, heval]
      exact (hmatch t ht).symm
  -- ## the two degree identities
  have hdegΦ : (tgrid F k m).natDegree = 2 * m * k := by
    have hsum : ∑ a ∈ range k, (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)).natDegree
        = ∑ _a ∈ range k, 2 * m :=
      Finset.sum_congr rfl fun a _ => LTr.pencil_natDegree hm hF _
    rw [tgrid, natDegree_prod _ _ (fun a _ => LTr.pencil_ne_zero hm hF _), hsum, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  have hdegΨ : (tgrid G ℓ n).natDegree = 2 * n * ℓ := by
    have hsum : ∑ b ∈ range ℓ, (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)).natDegree
        = ∑ _b ∈ range ℓ, 2 * n :=
      Finset.sum_congr rfl fun b _ => LTr.pencil_natDegree hn hG _
    rw [tgrid, natDegree_prod _ _ (fun b _ => LTr.pencil_ne_zero hn hG _), hsum, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  have hsumΦ : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m) = 2 * m * k := by
    rw [← hdegΦ]
    exact sum_rootMultiplicity_eq hΦne _ (by unfold tmarks; exact Finset.Subset.refl _)
  have hsumΨ : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid G ℓ n) = 2 * n * ℓ := by
    rw [← hdegΨ]
    refine sum_rootMultiplicity_eq hΨne _ ?_
    rw [← hmarks]
    unfold tmarks
    exact Finset.Subset.refl _
  -- ## split off the ramification orders
  have hsplitF : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m)
      = ∑ t ∈ tmarks F k m, (1 + rootMultiplicity t (LTr.ram F m)) :=
    Finset.sum_congr rfl fun t ht => by
      rw [mult_tgrid hm hF k (hne0 t ht), if_pos ht]; omega
  have hsplitG : ∑ t ∈ tmarks F k m, rootMultiplicity t (tgrid G ℓ n)
      = ∑ t ∈ tmarks F k m, (1 + rootMultiplicity t (LTr.ram G n)) :=
    Finset.sum_congr rfl fun t ht => by
      rw [mult_tgrid hn hG ℓ (hne0 t ht), if_pos (hmarks ▸ ht : t ∈ tmarks G ℓ n)]; omega
  have hcardF : 2 * (k * m)
      = (tmarks F k m).card + ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram F m) := by
    rw [show 2 * (k * m) = 2 * m * k from by ring, ← hsumΦ, hsplitF, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hcardG : 2 * (ℓ * n)
      = (tmarks F k m).card + ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) := by
    rw [show 2 * (ℓ * n) = 2 * n * ℓ from by ring, ← hsumΨ, hsplitG, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hboundG : ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) ≤ 2 * n := by
    have h := sum_mult_le (p := LTr.ram G n) (tmarks F k m)
    exact le_trans h (LTr.ram_natDegree_le hn hG)
  -- ## the squeeze
  have hnle : n ≤ ℓ * n := Nat.le_mul_of_pos_left n (by omega)
  have hcon' : k * m + n ≤ ℓ * n := by
    have hsub : (ℓ - 1) * n + n = ℓ * n := by rw [Nat.sub_mul, one_mul]; omega
    omega
  have key : ∀ P Q EC sF sG nn : ℕ, 2 * P = EC + sF → 2 * Q = EC + sG → sG ≤ 2 * nn →
      P + nn ≤ Q → sF = 0 ∧ sG = 2 * nn ∧ Q = P + nn := by
    intro P Q EC sF sG nn h1 h2 h3 h4
    omega
  obtain ⟨hsF0, hsG, hQP⟩ := key (k * m) (ℓ * n) (tmarks F k m).card _ _ n hcardF hcardG
    hboundG hcon'
  -- ## the extremal configuration
  have hordF : ∀ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram F m) = 0 :=
    fun t ht => Finset.sum_eq_zero_iff.mp hsF0 t ht
  have hramFne : LTr.ram F m ≠ 0 := ram_ne_zero hm hF0
  have hramF : ∀ t ∈ tmarks F k m, (LTr.ram F m).eval t ≠ 0 := by
    intro t ht he
    have := (rootMultiplicity_pos hramFne).mpr he
    rw [hordF t ht] at this
    omega
  have hsimple : ∀ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m) = 1 := by
    intro t ht
    rw [mult_tgrid hm hF k (hne0 t ht), if_pos ht, hordF t ht]
  have hcrit : ∀ s : 𝕜, s ∉ tmarks G ℓ n → rootMultiplicity s (LTr.ram G n) = 0 := by
    intro s hs
    by_contra hne
    have hs' : s ∉ tmarks F k m := by rwa [hmarks] at hs
    have h1 : ∑ t ∈ insert s (tmarks F k m), rootMultiplicity t (LTr.ram G n)
        = rootMultiplicity s (LTr.ram G n)
          + ∑ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) :=
      Finset.sum_insert hs'
    have h2 : ∑ t ∈ insert s (tmarks F k m), rootMultiplicity t (LTr.ram G n) ≤ 2 * n :=
      le_trans (sum_mult_le _) (LTr.ram_natDegree_le hn hG)
    omega
  have hExt : TExtremal F G k ℓ m n := ⟨hmarks, hsimple, hcrit⟩
  obtain ⟨c, hc0, hid⟩ := tgrid_identity hm hn hF hG hF0 hG0 hExt
  -- ## the constant `c` at `0`
  have hzpow : ∀ (M' : ℕ), 1 ≤ M' → ((0 : 𝕜)) ^ M' = 0 := fun M' h => zero_pow (by omega)
  have hΦ0 : (tgrid F k m).eval 0 = F.eval 0 ^ k := by
    have hterm : ∀ a ∈ range k, F.eval 0 + ((a + 1 : ℕ) : 𝕜) * (0 : 𝕜) ^ m = F.eval 0 := by
      intro a _; rw [hzpow m hm, mul_zero, add_zero]
    rw [eval_tgrid, Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hΨ0 : (tgrid G ℓ n).eval 0 = G.eval 0 ^ ℓ := by
    have hterm : ∀ b ∈ range ℓ, G.eval 0 + ((b + 1 : ℕ) : 𝕜) * (0 : 𝕜) ^ n = G.eval 0 := by
      intro b _; rw [hzpow n hn, mul_zero, add_zero]
    rw [eval_tgrid, Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hram0 : (LTr.ram G n).eval 0 = -(n : 𝕜) * G.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hn]
  have hcrel : c * (F.eval 0 ^ k * (-(n : 𝕜) * G.eval 0)) = G.eval 0 ^ ℓ := by
    have h := congrArg (eval 0) hid
    simp only [eval_mul, eval_C] at h
    rw [hΨ0, hΦ0, hram0] at h
    exact h.symm
  -- ## the sign-corrected constant
  set c' : 𝕜 := (-1 : 𝕜) ^ (k + ℓ) * c with hc'def
  have hc'0 : c' ≠ 0 := by
    rw [hc'def]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc0
  have hc'sq : c' ^ 2 = c ^ 2 := by
    rw [hc'def, mul_pow, neg_one_pow_sq, one_mul]
  -- ## the fibres are multiplicity-free, and give the levels
  have hdegrel : n * (ℓ - 1) = k * m := by
    have hsub : (ℓ - 1) * n + n = ℓ * n := by rw [Nat.sub_mul, one_mul]; omega
    have : (ℓ - 1) * n = k * m := by omega
    rw [mul_comm n (ℓ - 1)]; exact this
  have hnd : ∀ a < k, (LTr.fib F m ((a + 1 : ℕ) : 𝕜)).Nodup := by
    intro a ha
    refine fib_nodup_of_ram_ne hm hF hF0 fun t ht => ?_
    exact hramF t ((mem_level_iff hm hF hF0 ha t).mpr ht).1
  have hmemlev : ∀ a < k, ∀ t : 𝕜,
      (t ∈ tmarks F k m ∧ tlevel F k m t = a) ↔ t ∈ LTr.fib F m ((a + 1 : ℕ) : 𝕜) :=
    fun a ha t => mem_level_iff hm hF hF0 ha t
  -- ## the `Sys`
  have hjlt : ∀ t ∈ tmarks F k m, tlevel G ℓ n t < ℓ := fun t ht =>
    (tlevel_spec hn hG (hne0 t ht) (hmarks ▸ ht : t ∈ tmarks G ℓ n)).1
  have hjeval : ∀ t ∈ tmarks F k m,
      (LTr.pencil G n ((tlevel G ℓ n t + 1 : ℕ) : 𝕜)).eval t = 0 := fun t ht =>
    (tlevel_spec hn hG (hne0 t ht) (hmarks ▸ ht : t ∈ tmarks G ℓ n)).2
  have hqq : ∀ t ∈ tmarks F k m, rootMultiplicity t (LTr.ram G n) + 1
      = rootMultiplicity t (LTr.pencil G n ((tlevel G ℓ n t + 1 : ℕ) : 𝕜)) := fun t ht =>
    mult_ram_pencil hn hG (hne0 t ht) (hjeval t ht)
  obtain ⟨S, hSE, hSidx, hSjdx, hSqq⟩ :
      ∃ S : Sys 𝕜 k ℓ (2 * m) (2 * n), S.E = tmarks F k m ∧ S.idx = tlevel F k m ∧
        S.jdx = tlevel G ℓ n ∧ S.qq = fun t => rootMultiplicity t (LTr.ram G n) + 1 :=
    ⟨{ E := tmarks F k m
       idx := tlevel F k m
       jdx := tlevel G ℓ n
       qq := fun t => rootMultiplicity t (LTr.ram G n) + 1
       hℓ := hℓ
       hk := hk
       hM := by omega
       hidx := fun t ht => (tlevel_spec hm hF (hne0 t ht) ht).1
       hjdx := hjlt
       hq := fun t _ => by omega
       hlevel := fun a ha => card_filter_eq hm hF (hnd a ha) (hmemlev a ha)
       hglevel := by
         intro b hb
         have hcast : ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
               ((rootMultiplicity t (LTr.ram G n) + 1 : ℕ) : ℚ)
             = ((∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
               (rootMultiplicity t (LTr.ram G n) + 1) : ℕ) : ℚ) := by
           push_cast
           rfl
         rw [hcast]
         have hle : ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
             (rootMultiplicity t (LTr.ram G n) + 1) ≤ 2 * n := by
           have hrw : ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
                 (rootMultiplicity t (LTr.ram G n) + 1)
               = ∑ t ∈ (tmarks F k m).filter (fun t => tlevel G ℓ n t = b),
                 rootMultiplicity t (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)) := by
             refine Finset.sum_congr rfl fun t ht => ?_
             obtain ⟨htm, htb⟩ := mem_filter.mp ht
             rw [hqq t htm, htb]
           rw [hrw]
           exact le_trans (sum_mult_le _) (le_of_eq (LTr.pencil_natDegree hn hG _))
         exact_mod_cast hle
       hdeg := by
         have hsub : (ℓ - 1) * n + n = ℓ * n := by rw [Nat.sub_mul, one_mul]; omega
         have h1 : (ℓ - 1) * n = k * m := by omega
         calc (ℓ - 1) * (2 * n) = 2 * ((ℓ - 1) * n) := by ring
           _ = 2 * (k * m) := by rw [h1]
           _ = k * (2 * m) := by ring }, rfl, rfl, rfl, rfl⟩
  have hfilter : ∀ a : ℕ, S.E.filter (fun t => S.idx t = a)
      = (tmarks F k m).filter (fun t => tlevel F k m t = a) := by
    intro a
    ext t
    simp only [mem_filter, hSE, hSidx]
  -- ## `rv` is the local value of `H`
  have hrvcast : ∀ t ∈ tmarks F k m, ((S.rv t : ℚ) : 𝕜) = LTr.hval c' F m t := by
    intro t ht
    have ht0 := hne0 t ht
    obtain ⟨hia, hie⟩ := tlevel_spec hm hF ht0 ht
    have hfa : F.eval t = -(((tlevel F k m t + 1 : ℕ)) : 𝕜) * t ^ m := by
      rw [LTr.eval_pencil] at hie
      linear_combination hie
    have hgb : G.eval t = -(((tlevel G ℓ n t + 1 : ℕ)) : 𝕜) * t ^ n := by
      have h := hjeval t ht
      rw [LTr.eval_pencil] at h
      linear_combination h
    have hsim : rootMultiplicity t (LTr.pencil F m ((tlevel F k m t + 1 : ℕ) : 𝕜)) = 1 := by
      have h := mult_ram_pencil hm hF ht0 hie
      rw [hordF t ht] at h
      omega
    have h := hval_eq_rv (G := G) (ℓ := ℓ) (n := n) hm hn hF hG hid hdegrel ht0 hia (hjlt t ht)
      (show 1 ≤ rootMultiplicity t (LTr.ram G n) + 1 by omega) hfa hsim hgb (hqq t ht).symm
    rw [← hc'def] at h
    rw [h]
    simp only [Sys.rv, hSidx, hSjdx, hSqq]
    rw [Rat.cast_div, Rat.cast_mul, Strict.dP_cast, Strict.dP_cast, Rat.cast_natCast]
  -- ## the grid values of `S₁` and `S₂`
  have hS2 : ∀ a < k, ((S.S2 a : ℚ) : 𝕜) = LTr.htr c' F m 2 ((a + 1 : ℕ) : 𝕜) := by
    intro a ha
    rw [← htr_eq_sum_filter (F := F) (m := m) (c := c') (x := ((a + 1 : ℕ) : 𝕜)) (h := 2)
      (E := tmarks F k m) (P := fun t => tlevel F k m t = a) (hnd a ha) (hmemlev a ha)]
    rw [Sys.S2, hfilter a, rat_cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Rat.cast_pow, hrvcast t (mem_filter.mp ht).1]
  have hS1 : ∀ a < k, ((S.S1 a : ℚ) : 𝕜) = LTr.htr c' F m 1 ((a + 1 : ℕ) : 𝕜) := by
    intro a ha
    rw [← htr_eq_sum_filter (F := F) (m := m) (c := c') (x := ((a + 1 : ℕ) : 𝕜)) (h := 1)
      (E := tmarks F k m) (P := fun t => tlevel F k m t = a) (hnd a ha) (hmemlev a ha)]
    rw [Sys.S1, hfilter a, rat_cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [pow_one, hrvcast t (mem_filter.mp ht).1]
  -- ## `S₂` is a quadratic in the level, with rational leading coefficient
  obtain ⟨u, v, hq2⟩ := LTr.hsum_two hm hF hF0 c'
  obtain ⟨u1, hq1⟩ := LTr.hsum_one hm hF hF0 c'
  have hv : ∀ a < k, ((S.S2 a : ℚ) : 𝕜)
      = u + v * ((a : 𝕜) + 1) + 2 * (m : 𝕜) ^ 3 * c' ^ 2 * ((a : 𝕜) + 1) ^ 2 := by
    intro a ha
    rw [hS2 a ha, hq2]
    push_cast
    ring
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℚ, κ = (S.S2 0 - 2 * S.S2 1 + S.S2 2) / 2 := ⟨_, rfl⟩
  have e0 := hv 0 (by omega)
  have e1 := hv 1 (by omega)
  have e2 := hv 2 (by omega)
  push_cast at e0 e1 e2
  have hκcast : ((κ : ℚ) : 𝕜) = 2 * (m : 𝕜) ^ 3 * c' ^ 2 := by
    rw [hκdef]
    push_cast
    linear_combination e0 / 2 - e1 + e2 / 2
  have hκpos : 0 < κ := by
    refine hpos c κ hc0 hcrel ?_
    rw [hκcast, hc'sq]
  -- ## the `Tr`
  have hkcast : ((k - 1 : ℕ) : 𝕜) = (k : 𝕜) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hT : Tr S κ := by
    refine ⟨le_of_lt hκpos, ?_, ?_, ?_, ?_⟩
    · -- `conv`, in fact an equality
      intro a ha
      refine le_of_eq ?_
      refine Rat.cast_injective (α := 𝕜) ?_
      push_cast
      rw [hv a ha, hv 0 (by omega), hv (k - 1) (by omega), hκcast, hkcast]
      push_cast
      ring
    · -- `lin`
      intro a ha
      refine Rat.cast_injective (α := 𝕜) ?_
      push_cast
      rw [hS1 a (by omega), hS1 (a + 1) (by omega), hS1 (a + 2) (by omega), hq1, hq1, hq1]
      ring
    · -- `one`
      set P : 𝕜[X] := C c' * LTr.ram F m - X ^ m with hPdef
      have hP0 : P.eval 0 ≠ 0 := by
        rw [hPdef]
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        rw [hzpow m hm, sub_zero, ← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hm]
        exact mul_ne_zero hc'0 (mul_ne_zero (neg_ne_zero.mpr
          (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))) hF0)
      have hPne : P ≠ 0 := fun h => hP0 (by rw [h]; simp)
      have hPdeg : P.natDegree ≤ 2 * m := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (LTr.ram_natDegree_le hm hF)
        · rw [natDegree_X_pow]; omega
      have hsub : (S.E.filter fun t => S.rv t = 1) ⊆ P.roots.toFinset := by
        intro t ht
        obtain ⟨htm, hr1⟩ := mem_filter.mp ht
        rw [hSE] at htm
        have ht0 := hne0 t htm
        have h := hrvcast t htm
        rw [hr1] at h
        rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot, hPdef]
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        have h' : c' * (LTr.ram F m).eval t / t ^ m = 1 := by
          rw [LTr.hval] at h
          rw [← h]
          norm_num
        field_simp at h'
        linear_combination h'
      calc (S.E.filter fun t => S.rv t = 1).card ≤ P.roots.toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' _
        _ ≤ 2 * m := hPdeg
    · -- `neg_one`
      set P : 𝕜[X] := C c' * LTr.ram F m + X ^ m with hPdef
      have hP0 : P.eval 0 ≠ 0 := by
        rw [hPdef]
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [hzpow m hm, add_zero, ← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hm]
        exact mul_ne_zero hc'0 (mul_ne_zero (neg_ne_zero.mpr
          (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))) hF0)
      have hPne : P ≠ 0 := fun h => hP0 (by rw [h]; simp)
      have hPdeg : P.natDegree ≤ 2 * m := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (LTr.ram_natDegree_le hm hF)
        · rw [natDegree_X_pow]; omega
      have hsub : (S.E.filter fun t => S.rv t = -1) ⊆ P.roots.toFinset := by
        intro t ht
        obtain ⟨htm, hr1⟩ := mem_filter.mp ht
        rw [hSE] at htm
        have ht0 := hne0 t htm
        have h := hrvcast t htm
        rw [hr1] at h
        rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot, hPdef]
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        have h' : c' * (LTr.ram F m).eval t / t ^ m = -1 := by
          rw [LTr.hval] at h
          rw [← h]
          norm_num
        field_simp at h'
        linear_combination h'
      calc (S.E.filter fun t => S.rv t = -1).card ≤ P.roots.toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' _
        _ ≤ 2 * m := hPdeg
  -- ## the two branches
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact S.false_of_lt hlt hT (Or.inl hκpos)
  · subst heq
    exact S.false_equal hT hκpos

end JSP773.EqBA2
