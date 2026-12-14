import JSP773.DRank43
import JSP773.DRel
import JSP773.DPeilinGen

/-!
# Appendix D §4.3: `rank_test`

`left_kernel_trivial` says the rows (6) at `w = 3`, `x = y = 1` have full row rank on the columns
of slack above `s₀`, modulo `P`. Lifting that to characteristic zero gives a relation whose unique
least-slack term is `p₀`, which `no_relation_peilin` forbids.
-/

namespace JSP773.DRank43

open Finset Matrix Polynomial JSP773.Comp JSP773.Comp43 JSP773.DCheck JSP773.DSec1

/-! ### Integer entries of the rows -/

/-- `W_t = (-1)^t binom(K, t)` as an integer. -/
def WI (K t : ℕ) : ℤ := (-1) ^ t * (K.choose t : ℤ)

/-- `X_t = 2t - K` as an integer. -/
def XI (K t : ℕ) : ℤ := 2 * (t : ℤ) - (K : ℤ)

/-- The entry of row `(t, s)` at the column `T^r X^a Y^b` (`w = 3`, `i = j = 0`). -/
def entI (K L r a b t s : ℕ) : ℤ := WI K t ^ r * XI K t ^ a * (WI L s ^ (3 - r) * XI L s ^ b)

lemma entI_cast_zmod {K L : ℕ} (hK : K ≤ P) (hL : L ≤ P) (r a b t s : ℕ) :
    ((entI K L r a b t s : ℤ) : ZMod P) =
      (Wz K t ^ r * Xz K t ^ a) * (Wz L s ^ (3 - r) * Xz L s ^ b) := by
  simp only [Wz, Xz, Wn_cast, Xn_cast hK, Xn_cast hL, entI, WI, XI]
  push_cast
  ring

section field

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma entI_cast_field {K L : ℕ} {t s : ℕ} (ht : t ≤ K) (hs : s ≤ L) (r a b : ℕ) :
    ((entI K L r a b t s : ℤ) : 𝕜) =
      entryG (Wg K t) (pg K t) (Wg L s) (pg L s) 3 0 0 (consK 3 0 (1 : 𝕜) 1) (r, a, b) := by
  simp only [entryG, consK, Wg, W_pg ht, W_pg hs, pg, entI, WI, XI, Nat.choose_zero_right,
    Nat.sub_zero, one_pow, Nat.cast_one, mul_one]
  push_cast
  ring

end field

/-! ### The integer matrix of the certified columns -/

/-- Rows are the representative level pairs, columns the entries of `cl`. -/
def AI (K L u v : ℕ) (cl : List (ℕ × ℕ × ℕ)) :
    Matrix (Fin (nX K u) × Fin (nX L v)) (Fin cl.length) ℤ :=
  fun ts k => entI K L (cl[(k : ℕ)].1) (cl[(k : ℕ)].2.1) (cl[(k : ℕ)].2.2) (ts.1 : ℕ) (ts.2 : ℕ)

theorem AI_surjective {K L u v q pp r0 a0 b0 : ℕ}
    {PhiX PhiX' PhiY PhiY' : List (List ℕ)} {qX qY np qp : List ℕ} {g3 : List (ℕ × ℕ × ℕ)}
    (hX : sideOk K (πX K u) 1 2 (nX K u) PhiX PhiX' qX = true)
    (hY : sideOk L (v % 2) 2 1 (nX L v) PhiY PhiY' qY = true)
    (hTup : tupleOk K L u v q pp r0 a0 b0 PhiX PhiY g3 np qp = true) :
    Function.Surjective
      ((AI K L u v (colsL K L u v q pp (slk K L q pp r0 a0 b0) g3)).map
        (Int.cast : ℤ → ZMod P)).mulVec := by
  have hXK : K ≤ P := (sideOk_facts hX).hK
  have hYK : L ≤ P := (sideOk_facts hY).hK
  set cl := colsL K L u v q pp (slk K L q pp r0 a0 b0) g3 with hcl
  refine mulVec_surjective_of_vecMul_injective _ ?_
  intro w hw
  have hΛ := left_kernel_trivial hX hY hTup (Matrix.of fun α β => w (α, β)) ?_
  · funext ts
    obtain ⟨α, β⟩ := ts
    have := congrFun (congrFun hΛ α) β
    simpa using this
  · intro g hg
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hg
    have hwk := congrFun hw ⟨k, hk⟩
    simp only [vecMul, dotProduct, Matrix.map_apply, AI, Pi.zero_apply] at hwk
    rw [Fintype.sum_prod_type] at hwk
    rw [← hwk]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    rw [entI_cast_zmod hXK hYK]
    simp only [vz, Matrix.of_apply, hcl, hgk]
    ring

/-! ### The relation over a field of characteristic zero -/

section field2

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The certificate produces coefficients killing every row (6). -/
theorem exists_relation {K L u v q pp r0 a0 b0 : ℕ}
    {PhiX PhiX' PhiY PhiY' : List (List ℕ)} {qX qY np qp : List ℕ} {g3 : List (ℕ × ℕ × ℕ)}
    (hX : sideOk K (πX K u) 1 2 (nX K u) PhiX PhiX' qX = true)
    (hY : sideOk L (v % 2) 2 1 (nX L v) PhiY PhiY' qY = true)
    (hTup : tupleOk K L u v q pp r0 a0 b0 PhiX PhiY g3 np qp = true) :
    ∃ x : ℕ → 𝕜, ∀ t < nX K u, ∀ s < nX L v,
      ((entI K L r0 a0 b0 t s : ℤ) : 𝕜) +
        ∑ k ∈ range (colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).length, x k *
          (((entI K L
            ((colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).getD k (0, 0, 0)).1
            ((colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).getD k (0, 0, 0)).2.1
            ((colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).getD k (0, 0, 0)).2.2 t s : ℤ)) : 𝕜) =
        0 := by
  classical
  set cl := colsL K L u v q pp (slk K L q pp r0 a0 b0) g3 with hcl
  obtain ⟨x, hx⟩ := onto_of_onto_mod (𝕜 := 𝕜) (P := P) (AI K L u v cl)
    (AI_surjective hX hY hTup) (fun ts => -((entI K L r0 a0 b0 (ts.1 : ℕ) (ts.2 : ℕ) : ℤ) : 𝕜))
  refine ⟨fun k => if hk : k < cl.length then x ⟨k, hk⟩ else 0, fun t ht s hs => ?_⟩
  have h := congrFun hx (⟨t, ht⟩, ⟨s, hs⟩)
  simp only [mulVec, dotProduct, Matrix.map_apply, AI] at h
  rw [← Fin.sum_univ_eq_sum_range (fun k => (if hk : k < cl.length then x ⟨k, hk⟩ else 0) *
    (((entI K L (cl.getD k (0, 0, 0)).1 (cl.getD k (0, 0, 0)).2.1 (cl.getD k (0, 0, 0)).2.2
      t s : ℤ)) : 𝕜)) cl.length]
  have e : ∀ k : Fin cl.length,
      (if hk : (k : ℕ) < cl.length then x ⟨(k : ℕ), hk⟩ else 0) *
        (((entI K L (cl.getD (k : ℕ) (0, 0, 0)).1 (cl.getD (k : ℕ) (0, 0, 0)).2.1
          (cl.getD (k : ℕ) (0, 0, 0)).2.2 t s : ℤ)) : 𝕜) =
      ((entI K L cl[(k : ℕ)].1 cl[(k : ℕ)].2.1 cl[(k : ℕ)].2.2 t s : ℤ) : 𝕜) * x k := by
    intro k
    rw [dif_pos k.2, List.getD_eq_getElem _ _ k.2, Fin.eta, mul_comm]
  rw [sum_congr rfl (fun k _ => e k), h]
  ring

end field2

/-! ### Columns: shape, parity and slack -/

lemma mem_colsL_props {K L u v q pp : ℕ} {s0 : ℤ} {g3 : List (ℕ × ℕ × ℕ)}
    (hXπ : πX K u + 2 * (nX K u - 1) ≤ K) (hYπ : v % 2 + 2 * (nX L v - 1) ≤ L)
    (hg3 : g3.all (g3Ok K L u v q pp s0) = true) {z : ℕ × ℕ × ℕ}
    (hz : z ∈ colsL K L u v q pp s0 g3) :
    z.1 ≤ 3 ∧ (z.2.1 + K * z.1) % 2 = u % 2 ∧ (z.2.2 + L * (3 - z.1)) % 2 = v % 2 ∧
      s0 < slk K L q pp z.1 z.2.1 z.2.2 := by
  rcases List.mem_append.mp hz with hz' | hz'
  · rcases List.mem_append.mp hz' with hz'' | hz''
    · obtain ⟨α, hα, β, hβ, rfl, hslk⟩ := of_mem_d1L hz''
      refine ⟨by norm_num, ?_, ?_, hslk⟩
      · simp only [πX]; omega
      · simp only; omega
    · obtain ⟨α, hα, β, hβ, rfl, hslk⟩ := of_mem_u2L hz''
      refine ⟨by norm_num, ?_, ?_, hslk⟩
      · simp only [πX] at hXπ ⊢; omega
      · simp only at hYπ ⊢; omega
  · obtain ⟨h1, h2, h3, h4⟩ := g3Ok_sound (List.all_eq_true.mp hg3 _ hz')
    exact ⟨by rcases h1 with h | h <;> omega, h2, h3, h4⟩

/-- `q · slackT = m · slk` once `n q = m p`. -/
lemma slackT_scaled (K L q pp m n r a b : ℕ) (hmn : (n : ℤ) * q = (m : ℤ) * pp) :
    (q : ℤ) * slackT K L m n 3 1 1 (r, a, b) = (m : ℤ) * slk K L q pp r a b := by
  simp only [slackT, slk]
  push_cast
  linear_combination ((2 - (r : ℤ)) * L - 1 - b) * hmn

/-- The certificate for one slope and parity class. -/
def RankCert (K L u v q pp : ℕ) : Prop :=
  ∃ (r0 a0 b0 : ℕ) (PhiX PhiX' PhiY PhiY' : List (List ℕ)) (qX qY np qp : List ℕ)
    (g3 : List (ℕ × ℕ × ℕ)),
    sideOk K (πX K u) 1 2 (nX K u) PhiX PhiX' qX = true ∧
    sideOk L (v % 2) 2 1 (nX L v) PhiY PhiY' qY = true ∧
    tupleOk K L u v q pp r0 a0 b0 PhiX PhiY g3 np qp = true

section main

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The rows (6) at one level pair, from the relation the certificate produces. -/
lemma rows_of_relation {K L u v q pp r0 a0 b0 : ℕ} {g3 : List (ℕ × ℕ × ℕ)} {x : ℕ → 𝕜}
    {t s : ℕ} (ht : t ≤ K) (hs : s ≤ L)
    (hrel : ((entI K L r0 a0 b0 t s : ℤ) : 𝕜) +
      ∑ k ∈ range (colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).length, x k *
        (((entI K L
          ((colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).getD k (0, 0, 0)).1
          ((colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).getD k (0, 0, 0)).2.1
          ((colsL K L u v q pp (slk K L q pp r0 a0 b0) g3).getD k (0, 0, 0)).2.2 t s : ℤ)) : 𝕜) = 0) :
    rowsOK (tabCols (r0, a0, b0) (colsL K L u v q pp (slk K L q pp r0 a0 b0) g3))
      (tabC (r0, a0, b0) (colsL K L u v q pp (slk K L q pp r0 a0 b0) g3) x) 3 1 1
      (Wg K t) (pg K t) (Wg L s) (pg L s) 0 0 := by
  refine Or.inl ?_
  intro e d he hd hew hdw _ hh hhlt
  have hed : e = 1 ∧ d = 1 ∧ hh = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := hed
  rw [sum_tab]
  simp only [Nat.cast_one]
  rw [← entI_cast_field ht hs]
  simp only [← entI_cast_field ht hs]
  exact hrel


/-- **The §4.3 rank branch, with the Peilin exclusion as a hypothesis.**  Same statement as
`rank_test`, with `f`, `g` and `hlone` replaced by the two degrees `m`, `n` and
`PeilinExcl 𝕜 K L m n`: the one-pole case is `peilinExcl_of_lone`, the Laurent case
`peilinExcl_two`. -/
theorem rank_test_gen {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {K L u v q pp : ℕ} (hexcl : PeilinExcl 𝕜 K L m n)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * m ≤ n * ((L : ℤ) + 1))
    (hρH : (n : ℤ) * L < ((K : ℤ) + 1) * m)
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : n * q = m * pp)
    (hrank : RankCert K L u v q pp) : False := by
  classical
  obtain ⟨r0, a0, b0, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, hX, hY, hTup⟩ := hrank
  have hXf := sideOk_facts hX
  have hYf := sideOk_facts hY
  obtain ⟨x, hx⟩ := exists_relation (𝕜 := 𝕜) hX hY hTup
  have hT' := hTup
  simp only [tupleOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hT'
  obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hs0pos⟩, hpu⟩, hpv⟩, hg3all⟩, hg3len⟩, hnod⟩, hinvT⟩ := hT'
  set s0 := slk K L q pp r0 a0 b0 with hs0def
  set cl := colsL K L u v q pp s0 g3 with hcl
  set Cols := tabCols (r0, a0, b0) cl with hCols
  set c := tabC (r0, a0, b0) cl x with hc
  have hcolprops : ∀ z ∈ cl, z.1 ≤ 3 ∧ (z.2.1 + K * z.1) % 2 = u % 2 ∧
      (z.2.2 + L * (3 - z.1)) % 2 = v % 2 ∧ s0 < slk K L q pp z.1 z.2.1 z.2.2 :=
    fun z hz => mem_colsL_props hXf.hπ hYf.hπ hg3all hz
  have hnmem : (r0, a0, b0) ∉ cl := by
    intro h
    have := (hcolprops _ h).2.2.2
    simp only at this
    exact absurd this (lt_irrefl _)
  have hmemC : ∀ z ∈ Cols, z = (r0, a0, b0) ∨ z ∈ cl := by
    intro z hz
    rcases mem_insert.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_toFinset.mp h)
  have hc0 : c (r0, a0, b0) = 1 := by
    simp only [hc, tabC, if_true, add_eq_left]
    refine sum_eq_zero fun k hk => ?_
    rw [if_neg]
    intro he
    rw [List.getD_eq_getElem _ _ (mem_range.mp hk)] at he
    exact hnmem (he ▸ List.getElem_mem _)
  -- slack bookkeeping: `q · slackT = m · slk`
  have hmnZ : ((n : ℤ)) * q = (m : ℤ) * pp := by exact_mod_cast hmn
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hslk : ∀ z : ℕ × ℕ × ℕ,
      (q : ℤ) * slackT K L m n 3 1 1 z =
        (m : ℤ) * slk K L q pp z.1 z.2.1 z.2.2 := by
    intro z
    obtain ⟨r, a, b⟩ := z
    exact slackT_scaled K L q pp _ _ r a b hmnZ
  have hpos : ∀ z ∈ Cols, c z ≠ 0 → 0 < slackT K L m n 3 1 1 z := by
    intro z hz _
    have h1 : 0 < slk K L q pp z.1 z.2.1 z.2.2 := by
      rcases hmemC z hz with rfl | h
      · exact hs0pos
      · exact lt_trans hs0pos (hcolprops _ h).2.2.2
    nlinarith [hslk z]
  have huniq : ∀ z ∈ Cols, z ≠ (r0, a0, b0) → c z ≠ 0 →
      slackT K L m n 3 1 1 (r0, a0, b0) <
        slackT K L m n 3 1 1 z := by
    intro z hz hne _
    have h1 : s0 < slk K L q pp z.1 z.2.1 z.2.2 := by
      rcases hmemC z hz with rfl | h
      · exact absurd rfl hne
      · exact (hcolprops _ h).2.2.2
    nlinarith [hslk z, hslk (r0, a0, b0), mul_pos hmZ (sub_pos.mpr h1)]
  refine hexcl Cols c u v 3 1 1 (Cols.sup (fun z => z.2.1) + 1) (Cols.sup (fun z => z.2.2) + 1)
    le_rfl le_rfl (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ hpos
    (r0, a0, b0) (mem_insert_self _ _) (by rw [hc0]; exact one_ne_zero) huniq
  · intro z hz
    rcases hmemC z hz with rfl | h
    · exact hr0
    · exact (hcolprops _ h).1
  · intro z hz; exact Nat.lt_succ_of_le (le_sup (f := fun z => z.2.1) hz)
  · intro z hz; exact Nat.lt_succ_of_le (le_sup (f := fun z => z.2.2) hz)
  · intro z hz
    rcases hmemC z hz with rfl | h
    · exact hpu
    · exact (hcolprops _ h).2.1
  · intro z hz
    rcases hmemC z hz with rfl | h
    · exact hpv
    · exact (hcolprops _ h).2.2.1
  · intro i j hij t ht htn s hs hsn
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp only [Nat.add_zero] at htn hsn
    exact rows_of_relation ht hs (hx t htn s hsn)

/-- **The §4.3 rank branch.** With a rank certificate for the slope `pp/q` and the parity class
`(u, v)`, no `f, g` with Peilin's lone-mark property and that degree ratio exist. Same shape as
`cubic_test`, with the counting hypothesis replaced by the certificate. -/
theorem rank_test {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {K L u v q pp : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * f.natDegree ≤ g.natDegree * ((L : ℤ) + 1))
    (hρH : (g.natDegree : ℤ) * L < ((K : ℤ) + 1) * f.natDegree)
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : g.natDegree * q = f.natDegree * pp)
    (hrank : RankCert K L u v q pp) : False :=
  rank_test_gen hf hg (peilinExcl_of_lone hf hg hlone) hL0 hρL hρH hq hpq hmn hrank

end main

end JSP773.DRank43
