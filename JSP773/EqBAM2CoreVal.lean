import JSP773.EqBAM2CoreMark

/-!
# Appendix A, shared core: the extremal identity and the local value (plan_A §2.1(c)(d), §8.3(iv))

Two statements, both for the two-pole pencil:

* **`tgrid_identity`** — plan_A §2.1(c): in the extremal configuration

    `Ψ_ℓ = C c · Φ_k · Δ_G`,  `Ψ_ℓ = ∏_{b<ℓ}(G + (b+1)X^n)`,  `Φ_k = ∏_{a<k}(F + (a+1)X^m)`.

  **plan_A §9's correction, which §0–§7 got wrong, is built into the statement: there is no
  `(X - t₀)` factor.**  The two-pole `matching` is an *exact* equality of marked sets, so the
  multiplicity bookkeeping is `q = 1 + (q-1)` at every marked point with nothing left over
  (§2.1(c): "与单极点不同，这里没有 `(X - C t₀)` 因子，因为双极点是精确匹配").

* **`local_value` / `hval_eq_rv`** — plan_A §2.1(d), §8.3(iv): evaluating that identity at a marked
  point `τ` (where `f(τ) = -(a+1)`, `g(τ) = -(b+1)`, local degree `q`) gives

    `H(τ) = c'·Δ_F(τ)/τ^m = dP ℓ b / (dP k a · q)`,  `c' = (-1)^{k+ℓ}·c`,

  i.e. `LTr.hval c' F m τ` *is* the `Sys.rv` of plan_A §8.2.  The sign `(-1)^{k+ℓ}` comes from the
  two reindexings `∏_{b'≠b}(b'-b) = (-1)^{ℓ-1}·dP ℓ b` and `∏_{a'≠a}(a'-a) = (-1)^{k-1}·dP k a`;
  plan_A §8.3(iv) states it as `(-1)^{k-ℓ}`, the same sign for `ℓ ≤ k`.  `κ₀ = 2m³c'²` only sees
  `c'²`, so the sign does not reach `EqBAM2CoreCx.kappa_pos`.

All over a generic field.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqBA2

open Polynomial Finset JSP773.EqB

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

/-! ### The extremal configuration -/

/-- **plan_A §2.1(b).**  The two-pole extremal configuration: the marked sets coincide exactly,
`f` is unramified at every marked point, and `Δ_G` has no zero off the marked set. -/
structure TExtremal (F G : 𝕜[X]) (k ℓ m n : ℕ) : Prop where
  /-- §2.1(b): `matching` is an exact equality of marked sets (no unmatched point). -/
  marks_eq : tmarks G ℓ n = tmarks F k m
  /-- §2.1(b): `f` is unramified at each marked point, so `Φ_k` has simple roots there. -/
  simple : ∀ t ∈ tmarks F k m, rootMultiplicity t (tgrid F k m) = 1
  /-- §2.1(c): every `𝔾_m`-critical point of `g` is marked. -/
  crit : ∀ s : 𝕜, s ∉ tmarks G ℓ n → rootMultiplicity s (LTr.ram G n) = 0

lemma ram_ne_zero {G : 𝕜[X]} {n : ℕ} (hn : 1 ≤ n) (hG0 : G.eval 0 ≠ 0) : LTr.ram G n ≠ 0 := by
  intro h
  have := LTr.ram_coeff_zero (F := G) (m := n) hn
  rw [h, coeff_zero] at this
  have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_ne_zero (neg_ne_zero.mpr hn0) hG0) this.symm

lemma ram_eval_zero_ne {G : 𝕜[X]} {n : ℕ} (hn : 1 ≤ n) (hG0 : G.eval 0 ≠ 0) :
    (LTr.ram G n).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, LTr.ram_coeff_zero hn]
  have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (neg_ne_zero.mpr hn0) hG0

/-- **plan_A §2.1(c), with §9's correction: no `(X - t₀)` factor.** -/
theorem tgrid_identity {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0)
    (hG0 : G.eval 0 ≠ 0) (hE : TExtremal F G k ℓ m n) :
    ∃ c : 𝕜, c ≠ 0 ∧ tgrid G ℓ n = C c * (tgrid F k m * LTr.ram G n) := by
  classical
  have hL : tgrid G ℓ n ≠ 0 := tgrid_ne_zero hn hG ℓ
  have hFg : tgrid F k m ≠ 0 := tgrid_ne_zero hm hF k
  have hR : LTr.ram G n ≠ 0 := ram_ne_zero hn hG0
  have hq : tgrid F k m * LTr.ram G n ≠ 0 := mul_ne_zero hFg hR
  refine ⟨_, div_ne_zero (leadingCoeff_ne_zero.mpr hL) (leadingCoeff_ne_zero.mpr hq),
    Strict.eq_C_mul_of_mult hL hq fun t => ?_⟩
  rw [rootMultiplicity_mul hq]
  by_cases ht : t = 0
  · subst ht
    rw [rootMultiplicity_eq_zero (by simpa [IsRoot] using tgrid_eval_zero_ne hn hG0 ℓ),
      rootMultiplicity_eq_zero (by simpa [IsRoot] using tgrid_eval_zero_ne hm hF0 k),
      rootMultiplicity_eq_zero (by simpa [IsRoot] using ram_eval_zero_ne hn hG0)]
  · rw [mult_tgrid hn hG ℓ ht]
    by_cases hmem : t ∈ tmarks G ℓ n
    · have hmemF : t ∈ tmarks F k m := hE.marks_eq ▸ hmem
      rw [if_pos hmem, hE.simple t hmemF]
      omega
    · have hmemF : t ∉ tmarks F k m := fun h => hmem (hE.marks_eq ▸ h)
      rw [if_neg hmem, mult_tgrid hm hF k ht, if_neg hmemF, hE.crit t hmem]

/-! ### Reindexing the two grid products -/

/-- `∏_{j ≠ i} (j - i) = (-1)^{N-1}·dP N i`: the reindexing that produces the sign `(-1)^{k+ℓ}`. -/
lemma prod_erase_sub (N i : ℕ) (hi : i < N) :
    ∏ j ∈ (range N).erase i, ((j : 𝕜) - (i : 𝕜)) = (-1 : 𝕜) ^ (N - 1) * (Strict.dP N i : 𝕜) := by
  have hcard : ((range N).erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (mem_range.mpr hi), Finset.card_range]
  rw [Strict.dP, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

/-- The value of `∏_{a' ≠ a}(F + (a'+1)X^m)` at a marked point of level `a+1`. -/
lemma eval_erase_prod {F : 𝕜[X]} {m k a : ℕ} (ha : a < k) {τ : 𝕜}
    (hfa : F.eval τ = -(((a + 1 : ℕ)) : 𝕜) * τ ^ m) :
    (∏ a' ∈ (range k).erase a, LTr.pencil F m ((a' + 1 : ℕ) : 𝕜)).eval τ
      = τ ^ (m * (k - 1)) * ((-1 : 𝕜) ^ (k - 1) * (Strict.dP k a : 𝕜)) := by
  have hcard : ((range k).erase a).card = k - 1 := by
    rw [Finset.card_erase_of_mem (mem_range.mpr ha), Finset.card_range]
  rw [eval_prod]
  have hstep : ∀ a' ∈ (range k).erase a,
      (LTr.pencil F m ((a' + 1 : ℕ) : 𝕜)).eval τ = τ ^ m * ((a' : 𝕜) - (a : 𝕜)) := by
    intro a' _
    rw [LTr.eval_pencil, hfa]
    push_cast
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, hcard,
    prod_erase_sub (𝕜 := 𝕜) k a ha, ← pow_mul]

/-! ### The local value -/

/-- **plan_A §2.1(d), §8.3(iv): the local value.**  At a marked point `τ ≠ 0` of level `a+1` for
`f` and `b+1` for `g`, with `f` unramified and `g` of local degree `q`, the extremal identity
evaluates to `dP ℓ b = (-1)^{k+ℓ}·c·q·(Δ_F(τ)/τ^m)·dP k a`. -/
theorem local_value {F G : 𝕜[X]} {k ℓ m n : ℕ} {c : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hid : tgrid G ℓ n = C c * (tgrid F k m * LTr.ram G n))
    (hdeg : n * (ℓ - 1) = k * m)
    {τ : 𝕜} (hτ : τ ≠ 0) {a b q : ℕ} (ha : a < k) (hb : b < ℓ) (hq : 1 ≤ q)
    (hfa : F.eval τ = -(((a + 1 : ℕ)) : 𝕜) * τ ^ m)
    (hsimple : rootMultiplicity τ (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)) = 1)
    (hgb : G.eval τ = -(((b + 1 : ℕ)) : 𝕜) * τ ^ n)
    (hqmult : rootMultiplicity τ (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)) = q) :
    (Strict.dP ℓ b : 𝕜)
      = (-1 : 𝕜) ^ (k + ℓ) * c * (q : 𝕜) * ((LTr.ram F m).eval τ / τ ^ m) * (Strict.dP k a : 𝕜) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  set A : 𝕜[X] := LTr.pencil F m ((a + 1 : ℕ) : 𝕜) with hAdef
  set B : 𝕜[X] := LTr.pencil G n ((b + 1 : ℕ) : 𝕜) with hBdef
  have hAne : A ≠ 0 := LTr.pencil_ne_zero hm hF _
  have hBne : B ≠ 0 := LTr.pencil_ne_zero hn hG _
  -- factor `A = (X - τ)·w`
  obtain ⟨w, hw, hwnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hAne τ
  rw [hsimple, pow_one] at hw
  have hwt : w.eval τ ≠ 0 := fun h => hwnd (dvd_iff_isRoot.mpr h)
  -- factor `B = (X - τ)^{d+1}·u`
  obtain ⟨u, hu, hund⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hBne τ
  rw [hqmult] at hu
  have hut : u.eval τ ≠ 0 := fun h => hund (dvd_iff_isRoot.mpr h)
  -- `Δ_F(τ) = τ·w(τ)`
  have hramF : (LTr.ram F m).eval τ = τ * w.eval τ := by
    have h := congrArg (eval τ) (LTr.ram_pencil (F := F) (m := m) hm ((a + 1 : ℕ) : 𝕜))
    simp only [eval_sub, eval_mul, eval_X, eval_C] at h
    have hA0 : A.eval τ = 0 := by
      rw [hAdef, LTr.eval_pencil, hfa]; ring
    have hdA : (derivative A).eval τ = w.eval τ := by
      have := congrArg derivative hw
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at this
      have := congrArg (eval τ) this
      simpa using this
    rw [← hAdef] at h
    rw [← h, hdA, hA0, mul_zero, sub_zero]
  -- `Δ_G = (X - τ)^d · V`, `V(τ) = (d+1)·τ·u(τ)`
  set V : 𝕜[X] := C ((d : 𝕜) + 1) * X * u + (X - C τ) * (X * derivative u - C (n : 𝕜) * u) with hVdef
  have hramG : LTr.ram G n = (X - C τ) ^ d * V := by
    rw [← LTr.ram_pencil (F := G) (m := n) hn ((b + 1 : ℕ) : 𝕜), ← hBdef, hu, hVdef,
      derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hVt : V.eval τ = ((d : 𝕜) + 1) * τ * u.eval τ := by
    rw [hVdef]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, sub_self, zero_mul, add_zero]
  -- split the two grid products
  have hsplitG : tgrid G (ℓ' + 1) n = B * ∏ b' ∈ (range (ℓ' + 1)).erase b,
      LTr.pencil G n ((b' + 1 : ℕ) : 𝕜) := by
    rw [tgrid, hBdef]
    exact (Finset.mul_prod_erase _ _ (mem_range.mpr hb)).symm
  have hsplitF : tgrid F (k' + 1) m = A * ∏ a' ∈ (range (k' + 1)).erase a,
      LTr.pencil F m ((a' + 1 : ℕ) : 𝕜) := by
    rw [tgrid, hAdef]
    exact (Finset.mul_prod_erase _ _ (mem_range.mpr ha)).symm
  set Rb : 𝕜[X] := ∏ b' ∈ (range (ℓ' + 1)).erase b, LTr.pencil G n ((b' + 1 : ℕ) : 𝕜) with hRb
  set Sa : 𝕜[X] := ∏ a' ∈ (range (k' + 1)).erase a, LTr.pencil F m ((a' + 1 : ℕ) : 𝕜) with hSa
  -- cancel `(X - τ)^{d+1}` from the identity
  have key : (X - C τ) ^ (d + 1) * (u * Rb) = (X - C τ) ^ (d + 1) * (C c * w * Sa * V) := by
    calc (X - C τ) ^ (d + 1) * (u * Rb) = B * Rb := by rw [hu]; ring
      _ = tgrid G (ℓ' + 1) n := hsplitG.symm
      _ = C c * (tgrid F (k' + 1) m * LTr.ram G n) := hid
      _ = C c * ((A * Sa) * ((X - C τ) ^ d * V)) := by rw [← hsplitF, hramG]
      _ = C c * (((X - C τ) * w * Sa) * ((X - C τ) ^ d * V)) := by rw [hw]
      _ = (X - C τ) ^ (d + 1) * (C c * w * Sa * V) := by ring
  have key2 := mul_left_cancel₀ (pow_ne_zero (d + 1) (X_sub_C_ne_zero τ)) key
  have key3 := congrArg (eval τ) key2
  simp only [eval_mul, eval_C] at key3
  rw [hVt] at key3
  -- the two grid values
  have hRbv : Rb.eval τ = τ ^ (n * ℓ') * ((-1 : 𝕜) ^ ℓ' * (Strict.dP (ℓ' + 1) b : 𝕜)) := by
    have := eval_erase_prod (F := G) (m := n) (k := ℓ' + 1) (a := b) hb hgb
    rw [hRb]
    simpa using this
  have hSav : Sa.eval τ = τ ^ (m * k') * ((-1 : 𝕜) ^ k' * (Strict.dP (k' + 1) a : 𝕜)) := by
    have := eval_erase_prod (F := F) (m := m) (k := k' + 1) (a := a) ha hfa
    rw [hSa]
    simpa using this
  rw [hRbv, hSav] at key3
  -- `n·ℓ' = k·m = m·k' + m`
  have hdeg' : n * ℓ' = m * k' + m := by
    simp only [Nat.add_sub_cancel] at hdeg
    rw [hdeg]; ring
  rw [hdeg', pow_add] at key3
  -- cancel `u(τ)` and `τ^{m k'}`
  have hτm : (τ : 𝕜) ^ m ≠ 0 := pow_ne_zero _ hτ
  have hτk : (τ : 𝕜) ^ (m * k') ≠ 0 := pow_ne_zero _ hτ
  have hsign : ((-1 : 𝕜) ^ ℓ') * ((-1 : 𝕜) ^ ℓ') = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hUP : u.eval τ * (τ : 𝕜) ^ (m * k') ≠ 0 := mul_ne_zero hut hτk
  have hstep : u.eval τ * (τ : 𝕜) ^ (m * k') *
        ((τ : 𝕜) ^ m * ((-1 : 𝕜) ^ ℓ' * (Strict.dP (ℓ' + 1) b : 𝕜)))
      = u.eval τ * (τ : 𝕜) ^ (m * k') *
        (c * w.eval τ * ((-1 : 𝕜) ^ k' * (Strict.dP (k' + 1) a : 𝕜)) * (((d : 𝕜) + 1) * τ)) := by
    linear_combination key3
  have hstep2 := mul_left_cancel₀ hUP hstep
  have hfinal : (τ : 𝕜) ^ m * (Strict.dP (ℓ' + 1) b : 𝕜)
      = (-1 : 𝕜) ^ k' * (-1 : 𝕜) ^ ℓ' * c * ((d : 𝕜) + 1) * (τ * w.eval τ)
        * (Strict.dP (k' + 1) a : 𝕜) := by
    linear_combination ((-1 : 𝕜) ^ ℓ') * hstep2
      - ((τ : 𝕜) ^ m * (Strict.dP (ℓ' + 1) b : 𝕜)) * hsign
  have hqc : (((d + 1 : ℕ)) : 𝕜) = (d : 𝕜) + 1 := by push_cast; ring
  have hpow : (-1 : 𝕜) ^ (k' + 1 + (ℓ' + 1)) = (-1 : 𝕜) ^ k' * (-1 : 𝕜) ^ ℓ' := by
    rw [show k' + 1 + (ℓ' + 1) = (k' + ℓ') + 2 by ring, pow_add, pow_add]
    norm_num
  rw [hramF, hqc, hpow]
  field_simp
  linear_combination hfinal

/-- **The statement M2 consumes:** `LTr.hval c' F m τ` *is* `Sys.rv` at the marked point
(plan_A §8.2's `rv t = dP ℓ (jdx t) / (dP k (idx t) · qq t)`), with `c' = (-1)^{k+ℓ}·c`. -/
theorem hval_eq_rv {F G : 𝕜[X]} {k ℓ m n : ℕ} {c : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hid : tgrid G ℓ n = C c * (tgrid F k m * LTr.ram G n))
    (hdeg : n * (ℓ - 1) = k * m)
    {τ : 𝕜} (hτ : τ ≠ 0) {a b q : ℕ} (ha : a < k) (hb : b < ℓ) (hq : 1 ≤ q)
    (hfa : F.eval τ = -(((a + 1 : ℕ)) : 𝕜) * τ ^ m)
    (hsimple : rootMultiplicity τ (LTr.pencil F m ((a + 1 : ℕ) : 𝕜)) = 1)
    (hgb : G.eval τ = -(((b + 1 : ℕ)) : 𝕜) * τ ^ n)
    (hqmult : rootMultiplicity τ (LTr.pencil G n ((b + 1 : ℕ) : 𝕜)) = q) :
    LTr.hval ((-1 : 𝕜) ^ (k + ℓ) * c) F m τ
      = (Strict.dP ℓ b : 𝕜) / ((Strict.dP k a : 𝕜) * (q : 𝕜)) := by
  have hlv := local_value hm hn hF hG hid hdeg hτ ha hb hq hfa hsimple hgb hqmult
  have hdk : (Strict.dP k a : 𝕜) ≠ 0 := by
    have h := Strict.dP_ne_zero (n := k) (i := a) ha
    rw [← Strict.dP_cast]
    exact_mod_cast h
  have hqne : (q : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτm : (τ : 𝕜) ^ m ≠ 0 := pow_ne_zero _ hτ
  rw [LTr.hval, eq_div_iff (mul_ne_zero hdk hqne), hlv]
  field_simp

end JSP773.EqBA2
