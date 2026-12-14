import JSP773.DRank43Lin
import JSP773.DRank43Pack

/-!
# Appendix D §4.3: the cubic-rank branch (`rank_test`)

For one slope `ρ = p/q` and one parity class `(u, v)`, §4.3 asks that the terms whose slack exceeds
the least positive slack `s₀` have full row rank on Peilin's rows (6) (`w = 3`, `x = y = 1`). We
certify that rank structurally (see `Comp43`): an orthogonal-polynomial basis change on each grid
side makes the weight-1 / weight-2 families triangular, which kills every cell except a small
complementary set; there a square projected matrix is inverted mod `P`. The full row rank then
gives a relation with `p₀` (slack `s₀`) as unique least-slack term, which `no_relation_peilin`
rules out.
-/

namespace JSP773.DRank43

open Finset Matrix JSP773.Comp JSP773.Comp43 JSP773.DCheck

instance factPrimeP : Fact (Nat.Prime P) := ⟨by norm_num [P]⟩

/-- `W_t`, `X_t` of the grid of size `K + 1` as residues. -/
abbrev Wz (K t : ℕ) : ZMod P := ((Wn K t : ℕ) : ZMod P)
abbrev Xz (K t : ℕ) : ZMod P := ((Xn K t : ℕ) : ZMod P)

/-- The column vector `(W_t^e X_t^a)_{t < n}` mod `P`. -/
def vz (K n e a : ℕ) : Fin n → ZMod P := fun t => Wz K t ^ e * Xz K t ^ a

/-- A list-of-rows matrix read mod `P`. -/
def matZ (n m : ℕ) (Phi : List (List ℕ)) : Matrix (Fin n) (Fin m) (ZMod P) :=
  fun α t => (((Phi.getD α []).getD t 0 : ℕ) : ZMod P)

lemma natCast_ne_zero_of_lt {x : ℕ} (h0 : x ≠ 0) (hx : x < P) : ((x : ℕ) : ZMod P) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd; exact h0 (Nat.eq_zero_of_dvd_of_lt hd hx)

lemma xiv_lt (B a : ℕ) : xiv B a < P := Nat.mod_lt _ P_pos

theorem matZ_mulVec (K e n amax : ℕ) (Phi : List (List ℕ)) (hlen : Phi.length = n)
    (hrow : ∀ α < n, (Phi.getD α []).length = n ∧ ∀ t < n, (Phi.getD α []).getD t 0 < P)
    (hn : n * P * P ≤ 2 ^ S) {a : ℕ} (ha : a < amax) (α : Fin n) :
    (matZ n n Phi *ᵥ vz K n e a) α = ((xiv ((xiPack K e n amax Phi).getD α 0) a : ℕ) : ZMod P) := by
  rw [xiv_cast K e n amax Phi (hlen ▸ α.2) (hrow α α.2).1 (hrow α α.2).2 hn ha]
  simp only [mulVec, dotProduct, matZ, vz]
  rw [← Fin.sum_univ_eq_sum_range (fun t => (((Phi.getD α []).getD t 0 : ℕ) : ZMod P) *
    ((Wn K t : ℕ) : ZMod P) ^ e * ((Xn K t : ℕ) : ZMod P) ^ a) n]
  refine sum_congr rfl fun t _ => by ring

/-- What a side certificate gives. -/
structure SideFacts (K π e1 e2 n : ℕ) (Phi : List (List ℕ)) : Prop where
  hn : 0 < n
  hπ : π + 2 * (n - 1) ≤ K
  hK : K ≤ P
  hS : n * P * P ≤ 2 ^ S
  len : Phi.length = n
  rows : ∀ α < n, (Phi.getD α []).length = n ∧ ∀ t < n, (Phi.getD α []).getD t 0 < P
  inv : ∃ Φ' : Matrix (Fin n) (Fin n) (ZMod P), Φ' * matZ n n Phi = 1
  low : ∀ i α' : Fin n, i < α' → (matZ n n Phi *ᵥ vz K n e1 (π + 2 * i)) α' = 0
  lowd : ∀ i : Fin n, (matZ n n Phi *ᵥ vz K n e1 (π + 2 * i)) i ≠ 0
  high : ∀ i α' : Fin n, α' < i → (matZ n n Phi *ᵥ vz K n e2 (K - π - 2 * i)) α' = 0
  highd : ∀ i : Fin n, (matZ n n Phi *ᵥ vz K n e2 (K - π - 2 * i)) i ≠ 0

theorem sideOk_facts {K π e1 e2 n : ℕ} {Phi Phi' : List (List ℕ)} {qp : List ℕ}
    (h : sideOk K π e1 e2 n Phi Phi' qp = true) : SideFacts K π e1 e2 n Phi := by
  simp only [sideOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨hlen, hrow⟩ := matOk_sound h5
  have hxlen : ∀ e amax, (xiPack K e n amax Phi).length = n := by
    intro e amax; simp [xiPack, hlen]
  have hK1 : ∀ i < n, π + 2 * i < K + 1 := fun i hi => by omega
  have hK2 : ∀ i < n, K - π - 2 * i < K + 1 := fun i hi => by omega
  refine ⟨h1, h2, h3, h4, hlen, hrow, ?_, ?_, ?_, ?_, ?_⟩
  · -- the certified inverse
    obtain ⟨hl', hinv⟩ := invOk_sound h6
    refine ⟨matZ n n Phi', ?_⟩
    ext i j
    have e := hinv i i.2 j j.2
    simp only [List.length_map, hlen] at e
    have e' : (if (i : ℕ) = j then (1 : ZMod P) else 0) = if i = j then 1 else 0 := by
      simp [Fin.ext_iff]
    rw [mul_apply, one_apply, ← e', ← e, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp only [matZ]
    congr 2
    have hmap : (List.map packRow Phi).getD k 0 = packRow (Phi.getD k []) := by
      rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [hlen]; exact k.2)]
    rw [hmap, dig_packRow (fun t ht => (hrow k k.2).2 t (by rw [(hrow k k.2).1] at ht; exact ht)) j
      (by rw [(hrow k k.2).1]; exact j.2)]
  · intro i α' hlt
    have hA := allIdx_sound h7 α' (by rw [hxlen]; exact α'.2)
    simp only [List.all_eq_true, List.mem_range] at hA
    have := hA i i.2
    rw [if_pos (Fin.lt_def.mp hlt), beq_iff_eq] at this
    rw [matZ_mulVec K e1 n (K + 1) Phi hlen hrow h4 (hK1 i i.2),
      List.getD_eq_getElem _ 0 (by rw [hxlen]; exact α'.2), this]; simp
  · intro i
    have hA := allIdx_sound h7 i (by rw [hxlen]; exact i.2)
    simp only [List.all_eq_true, List.mem_range] at hA
    have := hA i i.2
    rw [if_neg (lt_irrefl _), if_pos rfl, bne_iff_ne] at this
    rw [matZ_mulVec K e1 n (K + 1) Phi hlen hrow h4 (hK1 i i.2),
      List.getD_eq_getElem _ 0 (by rw [hxlen]; exact i.2)]
    exact natCast_ne_zero_of_lt this (xiv_lt _ _)
  · intro i α' hlt
    have hA := allIdx_sound h8 α' (by rw [hxlen]; exact α'.2)
    simp only [List.all_eq_true, List.mem_range] at hA
    have := hA i i.2
    rw [if_pos (Fin.lt_def.mp hlt), beq_iff_eq] at this
    rw [matZ_mulVec K e2 n (K + 1) Phi hlen hrow h4 (hK2 i i.2),
      List.getD_eq_getElem _ 0 (by rw [hxlen]; exact α'.2), this]; simp
  · intro i
    have hA := allIdx_sound h8 i (by rw [hxlen]; exact i.2)
    simp only [List.all_eq_true, List.mem_range] at hA
    have := hA i i.2
    rw [if_neg (lt_irrefl _), if_pos rfl, bne_iff_ne] at this
    rw [matZ_mulVec K e2 n (K + 1) Phi hlen hrow h4 (hK2 i i.2),
      List.getD_eq_getElem _ 0 (by rw [hxlen]; exact i.2)]
    exact natCast_ne_zero_of_lt this (xiv_lt _ _)


/-! ### The tuple certificate -/

/-- Number of representative levels, and the parity offsets of the triangular families. -/
abbrev nX (K u : ℕ) : ℕ := (K + 2 - u % 2) / 2
abbrev πX (K u : ℕ) : ℕ := (u + K) % 2

/-- Weight-1 terms over the down-closed cells. -/
def d1L (K L u v q p : ℕ) (s0 : ℤ) : List (ℕ × ℕ × ℕ) :=
  (List.range (nX K u)).flatMap fun α => (List.range (nX L v)).filterMap fun β =>
    if s0 < slk K L q p 1 (πX K u + 2 * α) (v % 2 + 2 * β) then some (1, πX K u + 2 * α, v % 2 + 2 * β)
    else none

/-- Weight-2 terms over the up-closed cells. -/
def u2L (K L u v q p : ℕ) (s0 : ℤ) : List (ℕ × ℕ × ℕ) :=
  (List.range (nX K u)).flatMap fun α => (List.range (nX L v)).filterMap fun β =>
    if s0 < slk K L q p 2 (K - πX K u - 2 * α) (L - v % 2 - 2 * β)
    then some (2, K - πX K u - 2 * α, L - v % 2 - 2 * β) else none

lemma mem_d1L {K L u v q p : ℕ} {s0 : ℤ} {α β : ℕ} (hα : α < nX K u) (hβ : β < nX L v)
    (h : s0 < slk K L q p 1 (πX K u + 2 * α) (v % 2 + 2 * β)) :
    (1, πX K u + 2 * α, v % 2 + 2 * β) ∈ d1L K L u v q p s0 := by
  simp only [d1L, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨α, hα, β, hβ, by rw [if_pos h]⟩

lemma mem_u2L {K L u v q p : ℕ} {s0 : ℤ} {α β : ℕ} (hα : α < nX K u) (hβ : β < nX L v)
    (h : s0 < slk K L q p 2 (K - πX K u - 2 * α) (L - v % 2 - 2 * β)) :
    (2, K - πX K u - 2 * α, L - v % 2 - 2 * β) ∈ u2L K L u v q p s0 := by
  simp only [u2L, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨α, hα, β, hβ, by rw [if_pos h]⟩

lemma of_mem_d1L {K L u v q p : ℕ} {s0 : ℤ} {x : ℕ × ℕ × ℕ} (hx : x ∈ d1L K L u v q p s0) :
    ∃ α < nX K u, ∃ β < nX L v, x = (1, πX K u + 2 * α, v % 2 + 2 * β) ∧
      s0 < slk K L q p 1 (πX K u + 2 * α) (v % 2 + 2 * β) := by
  simp only [d1L, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hx
  obtain ⟨α, hα, β, hβ, h⟩ := hx
  split_ifs at h with hs
  · exact ⟨α, hα, β, hβ, (Option.some.inj h).symm, hs⟩

lemma of_mem_u2L {K L u v q p : ℕ} {s0 : ℤ} {x : ℕ × ℕ × ℕ} (hx : x ∈ u2L K L u v q p s0) :
    ∃ α < nX K u, ∃ β < nX L v, x = (2, K - πX K u - 2 * α, L - v % 2 - 2 * β) ∧
      s0 < slk K L q p 2 (K - πX K u - 2 * α) (L - v % 2 - 2 * β) := by
  simp only [u2L, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hx
  obtain ⟨α, hα, β, hβ, h⟩ := hx
  split_ifs at h with hs
  · exact ⟨α, hα, β, hβ, (Option.some.inj h).symm, hs⟩

lemma mem_cells {K L u v q p : ℕ} {s0 : ℤ} {α β : ℕ} :
    (α, β) ∈ cells K L u v q p s0 ↔ α < nX K u ∧ β < nX L v ∧
      slk K L q p 1 (πX K u + 2 * α) (v % 2 + 2 * β) ≤ s0 ∧
      slk K L q p 2 (K - πX K u - 2 * α) (L - v % 2 - 2 * β) ≤ s0 := by
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_filterMap, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨α', hα', β', hβ', h⟩
    split_ifs at h with hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hα', hβ', hs.1, hs.2⟩
  · rintro ⟨hα, hβ, h1, h2⟩
    exact ⟨α, hα, β, hβ, by rw [if_pos ⟨h1, h2⟩]⟩

lemma le_foldl_max : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init
  | [], init => ⟨le_rfl, by simp⟩
  | y :: ys, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max ys (max init y)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

/-- Monotonicity of the slack in the exponents. -/
lemma slk_anti {K L q p r a b a' b' : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) :
    slk K L q p r a b ≤ slk K L q p r a' b' := by
  unfold slk
  have h1 : (a' : ℤ) * q ≤ (a : ℤ) * q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
  have h2 : (b' : ℤ) * p ≤ (b : ℤ) * p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  linarith


/-- The admissible-column check unpacked. -/
lemma g3Ok_sound {K L u v q p : ℕ} {s0 : ℤ} {g : ℕ × ℕ × ℕ} (h : g3Ok K L u v q p s0 g = true) :
    (g.1 = 0 ∨ g.1 = 3) ∧ (g.2.1 + K * g.1) % 2 = u % 2 ∧ (g.2.2 + L * (3 - g.1)) % 2 = v % 2 ∧
      s0 < slk K L q p g.1 g.2.1 g.2.2 := by
  simp only [g3Ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The entries of the projected matrix. -/
lemma projRows_entry (K L u v q p : ℕ) (s0 : ℤ) (PhiX PhiY : List (List ℕ))
    (g3 : List (ℕ × ℕ × ℕ)) {c g : ℕ} (hc : c < (cells K L u v q p s0).length) (hg : g < g3.length) :
    ((projRows K L u v q p s0 PhiX PhiY g3).getD c []).getD g 0 =
      if g3[g].1 == 0 then
        xiv ((xiPack K 0 (nX K u) ((g3.map fun g => g.2.1).foldl max 0 + 1) PhiX).getD
            (cells K L u v q p s0)[c].1 0) g3[g].2.1 *
          xiv ((xiPack L 3 (nX L v) ((g3.map fun g => g.2.2).foldl max 0 + 1) PhiY).getD
            (cells K L u v q p s0)[c].2 0) g3[g].2.2 % P
      else
        xiv ((xiPack K 3 (nX K u) ((g3.map fun g => g.2.1).foldl max 0 + 1) PhiX).getD
            (cells K L u v q p s0)[c].1 0) g3[g].2.1 *
          xiv ((xiPack L 0 (nX L v) ((g3.map fun g => g.2.2).foldl max 0 + 1) PhiY).getD
            (cells K L u v q p s0)[c].2 0) g3[g].2.2 % P := by
  have hlen : (projRows K L u v q p s0 PhiX PhiY g3).length = (cells K L u v q p s0).length := by
    simp [projRows]
  rw [List.getD_eq_getElem (projRows K L u v q p s0 PhiX PhiY g3) [] (by rw [hlen]; exact hc)]
  unfold projRows
  simp only [List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map]

/-- Every row of the projected matrix has one entry per chosen column. -/
lemma projRows_len (K L u v q p : ℕ) (s0 : ℤ) (PhiX PhiY : List (List ℕ))
    (g3 : List (ℕ × ℕ × ℕ)) {c : ℕ} (hc : c < (cells K L u v q p s0).length) :
    ((projRows K L u v q p s0 PhiX PhiY g3).getD c []).length = g3.length := by
  have hlen : (projRows K L u v q p s0 PhiX PhiY g3).length = (cells K L u v q p s0).length := by
    simp [projRows]
  rw [List.getD_eq_getElem (projRows K L u v q p s0 PhiX PhiY g3) [] (by rw [hlen]; exact hc)]
  unfold projRows
  simp [List.getElem_map]

/-! ### The left kernel is trivial -/

/-- All columns the certificate uses: the two triangular families and the projected one. -/
def colsL (K L u v q p : ℕ) (s0 : ℤ) (g3 : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  d1L K L u v q p s0 ++ u2L K L u v q p s0 ++ g3

lemma mem_colsL_d1 {K L u v q p : ℕ} {s0 : ℤ} {g3 : List (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ}
    (h : x ∈ d1L K L u v q p s0) : x ∈ colsL K L u v q p s0 g3 :=
  List.mem_append_left _ (List.mem_append_left _ h)

lemma mem_colsL_u2 {K L u v q p : ℕ} {s0 : ℤ} {g3 : List (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ}
    (h : x ∈ u2L K L u v q p s0) : x ∈ colsL K L u v q p s0 g3 :=
  List.mem_append_left _ (List.mem_append_right _ h)

lemma mem_colsL_g3 {K L u v q p : ℕ} {s0 : ℤ} {g3 : List (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ}
    (h : x ∈ g3) : x ∈ colsL K L u v q p s0 g3 :=
  List.mem_append_right _ h

private theorem complementary_cells {K L u v q p r0 a0 b0 : ℕ}
    {PhiX PhiX' PhiY PhiY' : List (List ℕ)} {qX qY np qp : List ℕ} {g3 : List (ℕ × ℕ × ℕ)}
    (hX : sideOk K (πX K u) 1 2 (nX K u) PhiX PhiX' qX = true)
    (hY : sideOk L (v % 2) 2 1 (nX L v) PhiY PhiY' qY = true)
    (hTup : tupleOk K L u v q p r0 a0 b0 PhiX PhiY g3 np qp = true)
    (M : Matrix (Fin (nX K u)) (Fin (nX L v)) (ZMod P))
    (key : ∀ g ∈ colsL K L u v q p (slk K L q p r0 a0 b0) g3,
      ∑ α, ∑ β, (matZ (nX K u) (nX K u) PhiX *ᵥ vz K (nX K u) g.1 g.2.1) α * M α β * (matZ (nX L v) (nX L v) PhiY *ᵥ vz L (nX L v) (3 - g.1) g.2.2) β = 0)
    (hlow : ∀ (α : Fin (nX K u)) (β : Fin (nX L v)),
      (slk K L q p r0 a0 b0) < slk K L q p 1 (πX K u + 2 * (α : ℕ)) (v % 2 + 2 * (β : ℕ)) → M α β = 0)
    (hhigh : ∀ (α : Fin (nX K u)) (β : Fin (nX L v)),
      (slk K L q p r0 a0 b0) < slk K L q p 2 (K - πX K u - 2 * (α : ℕ)) (L - v % 2 - 2 * (β : ℕ)) → M α β = 0) :
    ∀ (α : Fin (nX K u)) (β : Fin (nX L v)),
      ((α : ℕ), (β : ℕ)) ∈ cells K L u v q p (slk K L q p r0 a0 b0) → M α β = 0 := by
  obtain ⟨hXn, hXπ, hXK, hXS, hXlen, hXrow, hXinv, hXlow, hXlowd, hXhigh, hXhighd⟩ :=
    sideOk_facts hX
  obtain ⟨hYn, hYπ, hYK, hYS, hYlen, hYrow, hYinv, hYlow, hYlowd, hYhigh, hYhighd⟩ :=
    sideOk_facts hY
  simp only [tupleOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTup
  obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hs0pos⟩, hpu⟩, hpv⟩, hg3all⟩, hg3len⟩, hnod⟩, hinvT⟩ := hTup
  set s0 := slk K L q p r0 a0 b0 with hs0def
  set Φ := matZ (nX K u) (nX K u) PhiX with hΦdef
  set Ψ := matZ (nX L v) (nX L v) PhiY with hΨdef
  intro α0 β0 hmem
  obtain ⟨c0, hc0⟩ := List.get_of_mem hmem
  set CL := cells K L u v q p s0 with hCL
  have hbd : ∀ c : Fin CL.length, CL[(c : ℕ)].1 < (nX K u) ∧ CL[(c : ℕ)].2 < (nX L v) := by
    intro c
    have hm : (CL[(c : ℕ)].1, CL[(c : ℕ)].2) ∈ CL := by simpa using List.getElem_mem c.2
    have := mem_cells.mp hm
    exact ⟨this.1, this.2.1⟩
  set cell : Fin CL.length → Fin (nX K u) × Fin (nX L v) :=
    fun c => (⟨CL[(c : ℕ)].1, (hbd c).1⟩, ⟨CL[(c : ℕ)].2, (hbd c).2⟩) with hcell
  have hng : g3.length = CL.length := hg3len
  -- the row lengths force `np.length = g3.length`
  obtain ⟨hrowslen, hinvrel⟩ := invOk_sound hinvT
  have hposc : 0 < CL.length := List.length_pos_of_mem hmem
  have hposg : 0 < g3.length := by omega
  have hnp : np.length = g3.length := by
    obtain ⟨_, hrow0⟩ := invOk_cols hinvT
    rw [← (hrow0 0 hposg).1, projRows_len K L u v q p s0 PhiX PhiY g3 (by omega)]
  set amx := ((g3.map fun g => g.2.1).foldl max 0 + 1) with hamx
  set amy := ((g3.map fun g => g.2.2).foldl max 0 + 1) with hamy
  have hax : ∀ g : Fin g3.length, g3[(g : ℕ)].2.1 < amx := by
    intro g
    exact Nat.lt_succ_of_le ((le_foldl_max _ 0).2 _
      (List.mem_map_of_mem (l := g3) (f := fun g => g.2.1) (List.getElem_mem g.2)))
  have hay : ∀ g : Fin g3.length, g3[(g : ℕ)].2.2 < amy := by
    intro g
    exact Nat.lt_succ_of_le ((le_foldl_max _ 0).2 _
      (List.mem_map_of_mem (l := g3) (f := fun g => g.2.2) (List.getElem_mem g.2)))
  -- the projected matrix has the certified entries
  have hA : ∀ (c : Fin CL.length) (g : Fin g3.length),
      (Φ *ᵥ vz K (nX K u) (g3[(g : ℕ)].1) (g3[(g : ℕ)].2.1)) (cell c).1 *
        (Ψ *ᵥ vz L (nX L v) (3 - g3[(g : ℕ)].1) (g3[(g : ℕ)].2.2)) (cell c).2 =
      ((((projRows K L u v q p s0 PhiX PhiY g3).getD (c : ℕ) []).getD (g : ℕ) 0 : ℕ) :
        ZMod P) := by
    intro c g
    rw [projRows_entry K L u v q p s0 PhiX PhiY g3 c.2 g.2]
    have hg3 := g3Ok_sound (List.all_eq_true.mp hg3all _ (List.getElem_mem g.2))
    rcases hg3.1 with h0 | h3
    · rw [if_pos (by rw [h0]; rfl), h0, show (3 : ℕ) - 0 = 3 from rfl,
        matZ_mulVec K 0 (nX K u) amx PhiX hXlen hXrow hXS (hax g) (cell c).1,
        matZ_mulVec L 3 (nX L v) amy PhiY hYlen hYrow hYS (hay g) (cell c).2,
        ZMod.natCast_mod, Nat.cast_mul]
    · rw [if_neg (by rw [h3]; decide), h3, show (3 : ℕ) - 3 = 0 from rfl,
        matZ_mulVec K 3 (nX K u) amx PhiX hXlen hXrow hXS (hax g) (cell c).1,
        matZ_mulVec L 0 (nX L v) amy PhiY hYlen hYrow hYS (hay g) (cell c).2,
        ZMod.natCast_mod, Nat.cast_mul]
  have hinj : Function.Injective cell := by
    intro c c' h
    have h1 : CL[(c : ℕ)] = CL[(c' : ℕ)] := by
      have ha := congrArg (fun z : Fin (nX K u) × Fin (nX L v) => ((z.1 : ℕ))) h
      have hb := congrArg (fun z : Fin (nX K u) × Fin (nX L v) => ((z.2 : ℕ))) h
      simp only [hcell] at ha hb
      exact Prod.ext ha hb
    exact Fin.ext (List.Nodup.getElem_inj_iff hnod |>.mp h1)
  have hout : ∀ (α : Fin (nX K u)) (β : Fin (nX L v)), (∀ c, cell c ≠ (α, β)) → M α β = 0 := by
    intro α β hne
    by_cases h1 : s0 < slk K L q p 1 (πX K u + 2 * (α : ℕ)) (v % 2 + 2 * (β : ℕ))
    · exact hlow α β h1
    by_cases h2 : s0 < slk K L q p 2 (K - πX K u - 2 * (α : ℕ)) (L - v % 2 - 2 * (β : ℕ))
    · exact hhigh α β h2
    · exfalso
      have hm : ((α : ℕ), (β : ℕ)) ∈ CL := mem_cells.mpr ⟨α.2, β.2, by omega, by omega⟩
      obtain ⟨c, hc⟩ := List.get_of_mem hm
      have hCc : CL[(c : ℕ)] = ((α : ℕ), (β : ℕ)) := by simpa using hc
      have e1 : CL[(c : ℕ)].1 = (α : ℕ) := congrArg Prod.fst hCc
      have e2 : CL[(c : ℕ)].2 = (β : ℕ) := congrArg Prod.snd hCc
      refine hne c (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp only [hcell] <;> assumption
  have hproj := kill_proj (nc := CL.length) (ng := g3.length) M cell hinj hout
    (fun (g : Fin g3.length) (α : Fin (nX K u)) =>
      (Φ *ᵥ vz K (nX K u) (g3[(g : ℕ)].1) (g3[(g : ℕ)].2.1)) α)
    (fun (g : Fin g3.length) (β : Fin (nX L v)) =>
      (Ψ *ᵥ vz L (nX L v) (3 - g3[(g : ℕ)].1) (g3[(g : ℕ)].2.2)) β)
    (fun (g : Fin g3.length) => key g3[(g : ℕ)] (mem_colsL_g3 (List.getElem_mem g.2)))
    (Matrix.of fun g c => ((dig S (np.getD (g : ℕ) 0) (c : ℕ) : ℕ) : ZMod P)) ?_
  · obtain ⟨c, hc⟩ := List.get_of_mem hmem
    have hCc : CL[(c : ℕ)] = ((α0 : ℕ), (β0 : ℕ)) := by simpa using hc
    have e1 : (cell c).1 = α0 := by
      refine Fin.ext ?_; simp only [hcell]; exact congrArg Prod.fst hCc
    have e2 : (cell c).2 = β0 := by
      refine Fin.ext ?_; simp only [hcell]; exact congrArg Prod.snd hCc
    have := hproj c
    rwa [e1, e2] at this
  · ext c j
    rw [mul_apply, one_apply]
    have e := hinvrel (c : ℕ) (by omega) (j : ℕ) (by omega)
    rw [hnp, ← Fin.sum_univ_eq_sum_range (fun g =>
      ((((projRows K L u v q p s0 PhiX PhiY g3).getD (c : ℕ) []).getD g 0 : ℕ) : ZMod P) *
        ((dig S (np.getD g 0) (j : ℕ) : ℕ) : ZMod P))] at e
    rw [show (if c = j then (1 : ZMod P) else 0) = if (c : ℕ) = (j : ℕ) then 1 else 0 by
      simp [Fin.ext_iff]]
    rw [← e]
    exact Finset.sum_congr rfl fun g _ => by rw [Matrix.of_apply, Matrix.of_apply, hA c g]

/-- The certificate kills every left-kernel vector of the rows (6) against `colsL`. -/
theorem left_kernel_trivial {K L u v q p r0 a0 b0 : ℕ}
    {PhiX PhiX' PhiY PhiY' : List (List ℕ)} {qX qY np qp : List ℕ} {g3 : List (ℕ × ℕ × ℕ)}
    (hX : sideOk K (πX K u) 1 2 (nX K u) PhiX PhiX' qX = true)
    (hY : sideOk L (v % 2) 2 1 (nX L v) PhiY PhiY' qY = true)
    (hTup : tupleOk K L u v q p r0 a0 b0 PhiX PhiY g3 np qp = true)
    (Λ : Matrix (Fin (nX K u)) (Fin (nX L v)) (ZMod P))
    (hker : ∀ g ∈ colsL K L u v q p (slk K L q p r0 a0 b0) g3,
      ∑ α, ∑ β, vz K (nX K u) g.1 g.2.1 α * Λ α β * vz L (nX L v) (3 - g.1) g.2.2 β = 0) :
    Λ = 0 := by
  obtain ⟨hXn, hXπ, hXK, hXS, hXlen, hXrow, hXinv, hXlow, hXlowd, hXhigh, hXhighd⟩ :=
    sideOk_facts hX
  obtain ⟨hYn, hYπ, hYK, hYS, hYlen, hYrow, hYinv, hYlow, hYlowd, hYhigh, hYhighd⟩ :=
    sideOk_facts hY
  have hTupCopy := hTup
  simp only [tupleOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTup
  obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hs0pos⟩, hpu⟩, hpv⟩, hg3all⟩, hg3len⟩, hnod⟩, hinvT⟩ := hTup
  set s0 := slk K L q p r0 a0 b0 with hs0def
  set Φ := matZ (nX K u) (nX K u) PhiX with hΦdef
  set Ψ := matZ (nX L v) (nX L v) PhiY with hΨdef
  obtain ⟨Φ', hΦ⟩ := hXinv
  obtain ⟨Ψ', hΨ⟩ := hYinv
  set M : Matrix (Fin (nX K u)) (Fin (nX L v)) (ZMod P) := Φ'ᵀ * Λ * Ψ' with hMdef
  -- the relation, read in the new coordinates
  have key : ∀ g ∈ colsL K L u v q p s0 g3,
      ∑ α, ∑ β, (Φ *ᵥ vz K (nX K u) g.1 g.2.1) α * M α β * (Ψ *ᵥ vz L (nX L v) (3 - g.1) g.2.2) β = 0 := by
    intro g hg
    rw [hMdef, bil_change Λ Φ Φ' Ψ Ψ' hΦ hΨ, dotProduct_mulVec_eq]
    exact hker g hg
  -- the down-closed region, killed by the weight-1 triangular family
  have hlow : ∀ (α : Fin (nX K u)) (β : Fin (nX L v)),
      s0 < slk K L q p 1 (πX K u + 2 * (α : ℕ)) (v % 2 + 2 * (β : ℕ)) → M α β = 0 := by
    refine kill_lower M (fun i α' => (Φ *ᵥ vz K (nX K u) 1 (πX K u + 2 * (i : ℕ))) α')
      (fun j β' => (Ψ *ᵥ vz L (nX L v) 2 (v % 2 + 2 * (j : ℕ))) β')
      (fun α α' h => hXlow α α' h) (fun α => hXlowd α)
      (fun β β' h => hYlow β β' h) (fun β => hYlowd β)
      (fun α β => s0 < slk K L q p 1 (πX K u + 2 * (α : ℕ)) (v % 2 + 2 * (β : ℕ))) ?_ ?_
    · intro α β α' β' h hα hβ
      exact lt_of_lt_of_le h (slk_anti (by omega) (by omega))
    · intro α β hD
      have := key (1, πX K u + 2 * (α : ℕ), v % 2 + 2 * (β : ℕ))
        (mem_colsL_d1 (mem_d1L α.2 β.2 hD))
      simpa using this
  -- the up-closed region, killed by the weight-2 triangular family
  have hhigh : ∀ (α : Fin (nX K u)) (β : Fin (nX L v)),
      s0 < slk K L q p 2 (K - πX K u - 2 * (α : ℕ)) (L - v % 2 - 2 * (β : ℕ)) → M α β = 0 := by
    refine kill_upper M (fun i α' => (Φ *ᵥ vz K (nX K u) 2 (K - πX K u - 2 * (i : ℕ))) α')
      (fun j β' => (Ψ *ᵥ vz L (nX L v) 1 (L - v % 2 - 2 * (j : ℕ))) β')
      (fun α α' h => hXhigh α α' h) (fun α => hXhighd α)
      (fun β β' h => hYhigh β β' h) (fun β => hYhighd β)
      (fun α β => s0 < slk K L q p 2 (K - πX K u - 2 * (α : ℕ)) (L - v % 2 - 2 * (β : ℕ))) ?_ ?_
    · intro α β α' β' h hα hβ
      exact lt_of_lt_of_le h (slk_anti (by omega) (by omega))
    · intro α β hU
      have := key (2, K - πX K u - 2 * (α : ℕ), L - v % 2 - 2 * (β : ℕ))
        (mem_colsL_u2 (mem_u2L α.2 β.2 hU))
      simpa using this
  -- the complementary cells, killed by the projected square matrix
  have hcells := complementary_cells hX hY hTupCopy M key hlow hhigh
  -- every entry of `M` vanishes, so `Λ` does
  refine eq_zero_of_change_eq_zero Λ Φ Φ' Ψ Ψ' hΦ hΨ ?_
  intro α β
  show M α β = 0
  by_cases h1 : s0 < slk K L q p 1 (πX K u + 2 * (α : ℕ)) (v % 2 + 2 * (β : ℕ))
  · exact hlow α β h1
  by_cases h2 : s0 < slk K L q p 2 (K - πX K u - 2 * (α : ℕ)) (L - v % 2 - 2 * (β : ℕ))
  · exact hhigh α β h2
  · exact hcells α β (mem_cells.mpr ⟨α.2, β.2, by omega, by omega⟩)

end JSP773.DRank43
