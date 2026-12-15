import JSP773.Interface
import JSP773.DistinctBound

/-!
# Appendix A milestone M4: the two-pole lower degree bound

With `f = F/X^m`, `g = G/X^n` (`deg F = 2m`, `deg G = 2n`, `F(0) ≠ 0`, `G(0) ≠ 0`), the `k` fibres
`A i = F + i·X^m` all share **one** ramification budget: the polynomial

  `Δ_F = X · F' - m · F`   (of degree `≤ 2m`, and nonzero because `Δ_F(0) = -m·F(0) ≠ 0`)

satisfies `X · (A i)' - m · (A i) = Δ_F` for every `i`, since the `X^m`-terms cancel. Hence a root of
`A i` of multiplicity `μ` contributes `μ - 1` to the order of `Δ_F`, and the root sets of the `A i`
are pairwise disjoint (a common root of `A i` and `A j` would be a root of `(i-j)X^m`, i.e. `0`,
excluded by `F(0) ≠ 0`). Summing over the `k` fibres:

  `2m·k ≤ #{distinct marked points} + 2m`.

The matching condition sends every marked point into the root set of some `G + j·X^n`, of which
there are at most `2n·ℓ` in total, giving `2m(k-1) ≤ 2nℓ`, i.e. `(k-1)m ≤ ℓn`.

Degenerate cases need no separate treatment: for `ℓ = 0` the chain yields `2m(k-1) ≤ 0`, which is the
goal, and for `k = 0, 1` the goal is trivial under `ℕ`-subtraction.

Note: this does **not** follow from `Polynomial.abc` (Mason–Stothers), which sees one fibre at a time
and only yields `#distinct ≥ 2m - #distinct(F)`.
-/

noncomputable section

namespace JSP773.EqB

open Polynomial

section Generic

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The `i`-th fibre polynomial `F + i·X^m`. -/
private def fib (F : 𝕜[X]) (m i : ℕ) : 𝕜[X] := F + C (i : 𝕜) * X ^ m

/-- The shared ramification polynomial `X·F' - m·F`. -/
private def ram (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

/-- The distinct roots of the `i`-th fibre. -/
private def fpts (F : 𝕜[X]) (m i : ℕ) : Finset 𝕜 := (fib F m i).roots.toFinset

/-- All distinct marked points of the `k` fibres. -/
private def fmarks (F : 𝕜[X]) (m k : ℕ) : Finset 𝕜 := (Finset.Icc 1 k).biUnion (fpts F m)

private lemma eval_fib (F : 𝕜[X]) (m i : ℕ) (t : 𝕜) :
    (fib F m i).eval t = F.eval t + (i : 𝕜) * t ^ m := by
  simp [fib]

private lemma eval_fib_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (fib F m i).eval 0 = F.eval 0 := by
  rw [eval_fib, zero_pow (by omega), mul_zero, add_zero]

private lemma fib_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (i : ℕ) :
    fib F m i ≠ 0 := by
  intro h
  exact h0 (by rw [← eval_fib_zero hm i, h, eval_zero])

private lemma natDegree_fib {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (i : ℕ) :
    (fib F m i).natDegree = 2 * m := by
  have hlt : (C (i : 𝕜) * X ^ m).natDegree < F.natDegree := by
    refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)) ?_
    omega
  rw [fib, natDegree_add_eq_left_of_natDegree_lt hlt, hF]

/-- The fibres share one ramification polynomial. -/
private lemma ram_fib (F : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    X * derivative (fib F m i) - C (m : 𝕜) * fib F m i = ram F m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [fib, ram, derivative_add, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
  ring

private lemma ram_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) :
    ram F m ≠ 0 := by
  have hmne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  intro h
  have hev : (ram F m).eval 0 = -((m : 𝕜) * F.eval 0) := by
    simp only [ram, eval_sub, eval_mul, eval_X, eval_C, zero_mul, zero_sub]
  rw [h, eval_zero] at hev
  exact mul_ne_zero hmne h0 (neg_eq_zero.1 hev.symm)

private lemma natDegree_ram_le {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (ram F m).natDegree ≤ 2 * m := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have h1 : (X * derivative F).natDegree ≤ 1 + (derivative F).natDegree := by
      simpa using (natDegree_mul_le (p := (X : 𝕜[X])) (q := derivative F))
    have h2 := natDegree_derivative_le F
    omega
  · exact (natDegree_C_mul_le _ _).trans_eq hF

/-- Multiplicity budget: a root of a fibre of multiplicity `μ` forces order `μ - 1` on `Δ_F`. -/
private lemma mult_le {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (i : ℕ) {t : 𝕜}
    (ht : (fib F m i).IsRoot t) :
    (fib F m i).rootMultiplicity t ≤ 1 + (ram F m).rootMultiplicity t := by
  set A := fib F m i with hA
  set μ := A.rootMultiplicity t with hμ
  have hAne : A ≠ 0 := fib_ne_zero hm h0 i
  have hμpos : 0 < μ := (rootMultiplicity_pos hAne).2 ht
  -- `(X - C t)^(μ-1)` divides `A`
  have hdvdA : (X - C t) ^ (μ - 1) ∣ A :=
    dvd_trans (pow_dvd_pow _ (by omega)) (pow_rootMultiplicity_dvd A t)
  -- and it divides `A'`
  have hder : (derivative A).rootMultiplicity t = μ - 1 := derivative_rootMultiplicity_of_root ht
  have hdvdA' : (X - C t) ^ (μ - 1) ∣ derivative A := by
    rw [← hder]; exact pow_rootMultiplicity_dvd _ _
  have hdvd : (X - C t) ^ (μ - 1) ∣ ram F m := by
    rw [← ram_fib F hm i]
    exact dvd_sub (Dvd.dvd.mul_left hdvdA' _) (Dvd.dvd.mul_left hdvdA _)
  have := (le_rootMultiplicity_iff (ram_ne_zero hm h0)).2 hdvd
  omega

/-- Per-fibre count: `2m = #distinct roots + Σ order of `Δ_F``. -/
private lemma fibre_count {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) (i : ℕ) :
    2 * m ≤ (fpts F m i).card + ∑ t ∈ fpts F m i, (ram F m).rootMultiplicity t := by
  have hAne : fib F m i ≠ 0 := fib_ne_zero hm h0 i
  have hcard : Multiset.card (fib F m i).roots = 2 * m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_fib hm hF]
  calc 2 * m = ∑ t ∈ fpts F m i, (fib F m i).roots.count t := by
        rw [← hcard, fpts, Multiset.toFinset_sum_count_eq]
    _ ≤ ∑ t ∈ fpts F m i, (1 + (ram F m).rootMultiplicity t) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [count_roots]
        refine mult_le hm h0 i ?_
        exact (mem_roots hAne).1 (Multiset.mem_toFinset.1 ht)
    _ = (fpts F m i).card + ∑ t ∈ fpts F m i, (ram F m).rootMultiplicity t := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

private lemma zero_notMem_fpts {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (i : ℕ) :
    (0 : 𝕜) ∉ fpts F m i := by
  intro h
  have := (mem_roots (fib_ne_zero hm h0 i)).1 (Multiset.mem_toFinset.1 h)
  rw [IsRoot, eval_fib_zero hm] at this
  exact h0 this

private lemma fpts_disjoint {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (fpts F m) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
  have e1 := (mem_roots (fib_ne_zero hm h0 i)).1 (Multiset.mem_toFinset.1 h1)
  have e2 := (mem_roots (fib_ne_zero hm h0 j)).1 (Multiset.mem_toFinset.1 h2)
  rw [IsRoot, eval_fib] at e1 e2
  have hsub : ((i : 𝕜) - (j : 𝕜)) * t ^ m = 0 := by
    have h : (i : 𝕜) * t ^ m = (j : 𝕜) * t ^ m := add_left_cancel (e1.trans e2.symm)
    rw [sub_mul, h, sub_self]
  have hne : ((i : 𝕜) - (j : 𝕜)) ≠ 0 := sub_ne_zero.2 (fun h => hij (Nat.cast_injective h))
  have ht0 : t = 0 := by
    have h := (mul_eq_zero.1 hsub).resolve_left hne
    exact (pow_eq_zero_iff (n := m) (by omega)).1 h
  subst ht0
  exact zero_notMem_fpts hm h0 i h1

/-- All `k` fibres share one budget of `2m`: there are at least `2m(k-1)` distinct marked points. -/
private theorem marks_ge {F : 𝕜[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) :
    2 * m * k ≤ (fmarks F m k).card + 2 * m := by
  have hdisj := fpts_disjoint (F := F) (m := m) hm h0 (Finset.Icc 1 k)
  have h1 : 2 * m * k ≤ (fmarks F m k).card +
      ∑ t ∈ fmarks F m k, (ram F m).rootMultiplicity t := by
    rw [fmarks, Finset.card_biUnion hdisj, Finset.sum_biUnion hdisj, ← Finset.sum_add_distrib]
    calc 2 * m * k = ∑ _i ∈ Finset.Icc 1 k, 2 * m := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => fibre_count hm hF h0 i
  have h2 : ∑ t ∈ fmarks F m k, (ram F m).rootMultiplicity t ≤ 2 * m := by
    calc ∑ t ∈ fmarks F m k, (ram F m).rootMultiplicity t
        = ∑ t ∈ fmarks F m k, (ram F m).roots.count t :=
          Finset.sum_congr rfl fun t _ => (count_roots _).symm
      _ ≤ Multiset.card (ram F m).roots := Fibre.sum_count_le _ _
      _ ≤ (ram F m).natDegree := card_roots' _
      _ ≤ 2 * m := natDegree_ram_le hm hF
  omega

/-- Upper bound: the `ℓ` fibres of `G` have at most `2nℓ` distinct roots in total. -/
private lemma marks_le {G : 𝕜[X]} {ℓ n : ℕ} (hn : 1 ≤ n) (hG : G.natDegree = 2 * n)
    (_h0 : G.eval 0 ≠ 0) :
    (fmarks G n ℓ).card ≤ 2 * n * ℓ := by
  calc (fmarks G n ℓ).card ≤ ∑ j ∈ Finset.Icc 1 ℓ, (fpts G n j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Icc 1 ℓ, 2 * n := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc (fpts G n j).card ≤ Multiset.card (fib G n j).roots := Multiset.toFinset_card_le _
          _ ≤ (fib G n j).natDegree := card_roots' _
          _ = 2 * n := natDegree_fib hn hG j
    _ = 2 * n * ℓ := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        simp [mul_comm]

/-- The generic two-pole lower degree bound. -/
private theorem lower_bound_generic {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 →
        (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (k - 1) * m ≤ ℓ * n := by
  -- the marked points of `F` are marked points of `G`
  have hsub : fmarks F m k ⊆ fmarks G n ℓ := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.1 ht
    have hroot := (mem_roots (fib_ne_zero hm hF0 i)).1 (Multiset.mem_toFinset.1 hti)
    rw [IsRoot, eval_fib] at hroot
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact zero_notMem_fpts hm hF0 i hti
    have hprod : (∏ i ∈ Finset.Icc 1 k, (F.eval t + (i : 𝕜) * t ^ m)) = 0 :=
      Finset.prod_eq_zero hi hroot
    obtain ⟨j, hj, hgj⟩ := Finset.prod_eq_zero_iff.1 (hmatch t ht0 hprod)
    refine Finset.mem_biUnion.2 ⟨j, hj, ?_⟩
    rw [fpts, Multiset.mem_toFinset, mem_roots (fib_ne_zero hn hG0 j), IsRoot, eval_fib]
    exact hgj
  have hchain : 2 * m * k ≤ 2 * n * ℓ + 2 * m :=
    le_trans (marks_ge hm hF hF0)
      (Nat.add_le_add_right ((Finset.card_le_card hsub).trans (marks_le hn hG hG0)) _)
  -- arithmetic, including the degenerate `k = 0`
  rcases k with _ | k'
  · simp
  · have hk : 2 * m * (k' + 1) = 2 * m * k' + 2 * m := by ring
    rw [hk] at hchain
    have h2 : 2 * (m * k') ≤ 2 * (n * ℓ) := by
      have : 2 * m * k' ≤ 2 * n * ℓ := by omega
      calc 2 * (m * k') = 2 * m * k' := by ring
        _ ≤ 2 * n * ℓ := this
        _ = 2 * (n * ℓ) := by ring
    have h3 : m * k' ≤ n * ℓ := Nat.le_of_mul_le_mul_left h2 (by omega)
    simpa [Nat.add_sub_cancel, mul_comm] using h3

end Generic

attribute [local instance] Classical.decEq

open OAI.NumberTheory.Vojta.Unbounded.Four

/-- **Milestone M4** (two-pole lower degree bound): `(k - 1) m ≤ ℓ n`. -/
theorem twoPole_lower_degree_bound {k ℓ : ℕ} (D : TwoPoleData k ℓ) :
    (k - 1) * D.m ≤ ℓ * D.n :=
  lower_bound_generic D.m_pos (D.m_pos.trans D.m_le) D.degF D.degG D.F0 D.G0
    (fun τ hτ => (D.matching τ hτ).mp)

end JSP773.EqB
