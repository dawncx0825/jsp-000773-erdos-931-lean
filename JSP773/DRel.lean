import JSP773.DCheckSound
import JSP773.DBridge

/-!
# Appendix D §4.1: a passing certificate gives a relation table satisfying Peilin's rows

`certOk R S np qp = true` says `M N ≡ I (mod P)` for the rows `M` of (6) reduced mod `P`.
Here we identify those residues with the true integer entries, lift to a char-0 field `𝕜`, and
solve for a table `c` with `c spec = 1` that satisfies every row Peilin imposes.
-/

namespace JSP773.DCheck

open JSP773.Comp

open Finset JSP773.DSec1

lemma binom_succ (n k : ℕ) : binom n (k + 1) = binom n k * (n - k) / (k + 1) := by
  simp only [binom, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom_succ, ih]
    exact Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq n k).symm

/-- The true integer factor of the last block of (6). -/
def kZ (w : ℕ) : Kind → ℕ → ℤ
  | .cons uu vv hh, d => (d.choose hh : ℤ) * (uu : ℤ) ^ d * (vv : ℤ) ^ (w - d)
  | .cap r, d => if d = r then 1 else 0

/-- The true integer entry of (6). -/
def entZ (R : Rec) (D : ℕ × ℕ × Kind × ℕ × ℕ) (p : ℕ × ℕ × ℕ) : ℤ :=
  ((-1) ^ D.2.2.2.1 * ((R.k - 1).choose D.2.2.2.1 : ℤ)) ^ p.1 *
      (2 * (D.2.2.2.1 : ℤ) - (R.k - 1 : ℕ)) ^ (p.2.1 - D.1) * (p.2.1.choose D.1 : ℤ) *
    (((-1) ^ D.2.2.2.2 * ((R.l - 1).choose D.2.2.2.2 : ℤ)) ^ (R.w - p.1) *
      (2 * (D.2.2.2.2 : ℤ) - (R.l - 1 : ℕ)) ^ (p.2.2 - D.2.1) * (p.2.2.choose D.2.1 : ℤ)) *
    kZ R.w D.2.2.1 p.1

lemma pw_cast (b e : ℕ) : ((pw b e : ℕ) : ZMod P) = (b : ZMod P) ^ e := by
  simp [pw, ZMod.natCast_mod]

lemma Xn_cast {K t : ℕ} (hK : K ≤ P) : ((Xn K t : ℕ) : ZMod P) = 2 * (t : ZMod P) - (K : ZMod P) := by
  rw [Xn, ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast; rw [ZMod.natCast_self]; ring

lemma Wn_cast (K t : ℕ) : ((Wn K t : ℕ) : ZMod P) = (-1) ^ t * (K.choose t : ZMod P) := by
  have hlt : binom K t % P ≤ P := (Nat.mod_lt _ (by decide : 0 < P)).le
  unfold Wn
  split_ifs with h
  · rw [ZMod.natCast_mod, Nat.cast_sub hlt, ZMod.natCast_self, ZMod.natCast_mod, binom_eq,
      Odd.neg_one_pow (Nat.odd_iff.mpr h)]
    ring
  · rw [ZMod.natCast_mod, binom_eq, Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
    ring

lemma kap_cast (w : ℕ) (κ : Kind) (d : ℕ) : ((kap w κ d : ℕ) : ZMod P) = ((kZ w κ d : ℤ) : ZMod P) := by
  cases κ with
  | cons uu vv hh => simp [kap, kZ, ZMod.natCast_mod, pw_cast, binom_eq]
  | cap r => simp only [kap, kZ]; split_ifs <;> simp

theorem entN_cast {R : Rec} (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P) (D : ℕ × ℕ × Kind × ℕ × ℕ)
    (p : ℕ × ℕ × ℕ) : ((entN R D p : ℕ) : ZMod P) = ((entZ R D p : ℤ) : ZMod P) := by
  simp only [entN, ZMod.natCast_mod, Nat.cast_mul, pw_cast, Xn_cast hK, Xn_cast hL, Wn_cast,
    binom_eq, kap_cast, entZ]
  push_cast
  ring


section field

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The last factor of (6) as a function of `r`, in `𝕜`. -/
def kK (w : ℕ) : Kind → ℕ → 𝕜
  | .cons uu vv hh => consK w hh (uu : 𝕜) (vv : 𝕜)
  | .cap r => capK r

lemma kZ_cast (w : ℕ) (κ : Kind) (d : ℕ) : ((kZ w κ d : ℤ) : 𝕜) = kK w κ d := by
  cases κ with
  | cons uu vv hh => simp [kZ, kK, consK]
  | cap r => simp only [kZ, kK, capK]; split_ifs <;> simp

theorem entZ_cast {R : Rec} {D : ℕ × ℕ × Kind × ℕ × ℕ} (ht : D.2.2.2.1 ≤ R.k - 1)
    (hs : D.2.2.2.2 ≤ R.l - 1) (p : ℕ × ℕ × ℕ) :
    ((entZ R D p : ℤ) : 𝕜) = entryG (Wg (R.k - 1) D.2.2.2.1) (pg (R.k - 1) D.2.2.2.1)
      (Wg (R.l - 1) D.2.2.2.2) (pg (R.l - 1) D.2.2.2.2) R.w D.1 D.2.1 (kK R.w D.2.2.1) p := by
  rw [Wg, Wg, W_pg ht, W_pg hs, entZ, entryG, pg, pg]
  push_cast
  rw [kZ_cast]


lemma mem_descs {R : Rec} {i j t s : ℕ} {κ : Kind} (hij : i + j < R.w - R.x - R.y)
    (hκ : κ ∈ consRows R.w R.x R.y i j) (ht : t < (R.k - 1 + 2 - (R.u + i) % 2) / 2)
    (hs : s < (R.l - 1 + 2 - (R.v + j) % 2) / 2) : (i, j, κ, t, s) ∈ descs R := by
  simp only [descs, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨i, by omega, j, by omega, κ, hκ, t, ht, s, hs, rfl⟩

lemma descs_bounds {R : Rec} {D : ℕ × ℕ × Kind × ℕ × ℕ} (h : D ∈ descs R) :
    D.2.2.2.1 ≤ R.k - 1 ∧ D.2.2.2.2 ≤ R.l - 1 := by
  obtain ⟨i, j, κ, t, s⟩ := D
  simp only [descs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, _, _, t', ht, s', hs, rfl, rfl, rfl, rfl, rfl⟩ := h
  dsimp only; constructor <;> omega

/-- Linear algebra: `M N ≡ I (mod P)` with `P ≥ 2` makes `M` onto over a char-0 field. -/
theorem exists_mulVec_eq {r c P : ℕ} (hP : 2 ≤ P) (M : Matrix (Fin r) (Fin c) ℤ)
    (N : Matrix (Fin c) (Fin r) ℤ)
    (h : ∀ i j, (((M * N) i j : ℤ) : ZMod P) = (1 : Matrix (Fin r) (Fin r) (ZMod P)) i j)
    (b : Fin r → 𝕜) : ∃ x : Fin c → 𝕜, (M.map (Int.cast : ℤ → 𝕜)).mulVec x = b := by
  have hfact : Fact (1 < P) := ⟨by omega⟩
  have hdet : (M * N).det ≠ 0 := by
    intro h0
    have : (Int.castRingHom (ZMod P)).mapMatrix (M * N) = 1 := by ext i j; simpa using h i j
    have h1 := congrArg Matrix.det this
    rw [Matrix.det_one, ← RingHom.map_det, h0, map_zero] at h1
    exact zero_ne_one h1
  set G := (Int.castRingHom 𝕜).mapMatrix (M * N)
  have hG : IsUnit G.det := by
    rw [isUnit_iff_ne_zero, ← RingHom.map_det]
    simpa using hdet
  refine ⟨(N.map (Int.cast : ℤ → 𝕜)).mulVec (G⁻¹.mulVec b), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hMN : M.map (Int.cast : ℤ → 𝕜) * N.map (Int.cast : ℤ → 𝕜) = G := by
    simp only [G, RingHom.mapMatrix_apply]
    rw [Matrix.map_mul]; rfl
  rw [hMN, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- **A passing certificate makes the true rows of (6) onto**: any right-hand side is reached. -/
theorem cert_solve {R : Rec} {S : ℕ} {np qp : List ℕ} (h : CertOK R S np qp)
    (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P) (b : ℕ → 𝕜) :
    ∃ x : ℕ → 𝕜, ∀ idx < (descs R).length,
      ∑ k ∈ range (cols R).length,
        ((entZ R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)) : ℤ) : 𝕜) * x k = b idx := by
  obtain ⟨hlen, -, hrow⟩ := certOK_sound h
  set r := (descs R).length
  set c := (cols R).length
  let M : Matrix (Fin r) (Fin c) ℤ := fun i k => entZ R ((descs R).getD i dD) ((cols R).getD k (0, 0, 0))
  let N : Matrix (Fin c) (Fin r) ℤ := fun k j => (dig S (np.getD k 0) j : ℤ)
  have hMN : ∀ i j, (((M * N) i j : ℤ) : ZMod P) = (1 : Matrix (Fin r) (Fin r) (ZMod P)) i j := by
    intro i j
    have hi : (i : ℕ) < qp.length := hlen ▸ i.2
    have hj : (j : ℕ) < qp.length := hlen ▸ j.2
    have e := congrArg (fun n : ℕ => (n : ZMod P)) (hrow i hi j hj)
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, entN_cast hK hL] at e
    rw [Matrix.mul_apply, Int.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => ((entZ R ((descs R).getD i dD) ((cols R).getD k (0, 0, 0)) : ℤ) : ZMod P) *
        ((dig S (np.getD k 0) j : ℕ) : ZMod P)) c] at e
    simp only [M, N, Int.cast_mul, Int.cast_natCast]
    rw [e, Matrix.one_apply]
    have : ((P : ℕ) : ZMod P) = 0 := ZMod.natCast_self P
    rw [this, zero_mul, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun h => hij (Fin.ext h.symm)), if_neg hij]; simp
  obtain ⟨x, hx⟩ := exists_mulVec_eq (𝕜 := 𝕜) (by decide : 2 ≤ P) M N hMN (fun i => b i)
  refine ⟨fun k => if hk : k < c then x ⟨k, hk⟩ else 0, fun idx hidx => ?_⟩
  have := congrFun hx ⟨idx, hidx⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M] at this
  rw [← this, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.is_lt, dite_true, Fin.eta]; rfl


/-- The relation table: the specified term with coefficient `1` plus the solved columns. -/
def tabCols (spec : ℕ × ℕ × ℕ) (cl : List (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) := insert spec cl.toFinset

def tabC (spec : ℕ × ℕ × ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → 𝕜) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  (if p = spec then 1 else 0) + ∑ k ∈ range cl.length, if cl.getD k (0, 0, 0) = p then x k else 0

lemma getD_mem_tabCols (spec : ℕ × ℕ × ℕ) {cl : List (ℕ × ℕ × ℕ)} {k : ℕ} (hk : k < cl.length) :
    cl.getD k (0, 0, 0) ∈ tabCols spec cl := by
  rw [List.getD_eq_getElem _ _ hk]
  exact mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem hk))

lemma sum_tab (spec : ℕ × ℕ × ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → 𝕜) (F : ℕ × ℕ × ℕ → 𝕜) :
    ∑ p ∈ tabCols spec cl, tabC spec cl x p * F p =
      F spec + ∑ k ∈ range cl.length, x k * F (cl.getD k (0, 0, 0)) := by
  simp only [tabC, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_mul]
  rw [sum_ite_eq' (tabCols spec cl), if_pos (show spec ∈ tabCols spec cl from mem_insert_self _ _), sum_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [sum_ite_eq, if_pos (getD_mem_tabCols spec (mem_range.mp hk))]

lemma consRows_cases (w x y i j : ℕ) :
    consRows w x y i j = (List.range (w + 1)).map Kind.cap ∨
      consRows w x y i j = (coprimePairs w).flatMap fun pr =>
        (List.range (w - (x + i) * pr.1 - (y + j) * pr.2)).map fun hh => Kind.cons pr.1 pr.2 hh := by
  unfold consRows
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **A passing certificate gives Peilin's table**: for the specified term `spec`, a table with
`c spec = 1 + (solved part)` satisfying every row Peilin imposes at the representative levels. -/
theorem cert_rows {R : Rec} {S : ℕ} {np qp : List ℕ} (h : CertOK R S np qp)
    (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P) (spec : ℕ × ℕ × ℕ) :
    ∃ x : ℕ → 𝕜, ∀ i j, i + j < R.w - R.x - R.y →
      ∀ t ≤ R.k - 1, t < (R.k - 1 + 2 - (R.u + i) % 2) / 2 →
      ∀ s ≤ R.l - 1, s < (R.l - 1 + 2 - (R.v + j) % 2) / 2 →
        rowsOK (tabCols spec (cols R)) (tabC spec (cols R) x) R.w R.x R.y
          (Wg (R.k - 1) t) (pg (R.k - 1) t) (Wg (R.l - 1) s) (pg (R.l - 1) s) i j := by
  obtain ⟨x, hx⟩ := cert_solve (𝕜 := 𝕜) h hK hL
    (fun idx => -((entZ R ((descs R).getD idx dD) spec : ℤ) : 𝕜))
  refine ⟨x, ?_⟩
  have hD : ∀ D ∈ descs R, ∑ p ∈ tabCols spec (cols R), tabC spec (cols R) x p *
      entryG (Wg (R.k - 1) D.2.2.2.1) (pg (R.k - 1) D.2.2.2.1) (Wg (R.l - 1) D.2.2.2.2)
        (pg (R.l - 1) D.2.2.2.2) R.w D.1 D.2.1 (kK R.w D.2.2.1) p = 0 := by
    intro D hDm
    obtain ⟨hb1, hb2⟩ := descs_bounds hDm
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hDm
    have e := hx idx hidx
    rw [List.getD_eq_getElem _ _ hidx] at e
    rw [sum_tab, ← entZ_cast hb1 hb2]
    have : ∑ k ∈ range (cols R).length, x k * entryG (Wg (R.k - 1) (descs R)[idx].2.2.2.1)
        (pg (R.k - 1) (descs R)[idx].2.2.2.1) (Wg (R.l - 1) (descs R)[idx].2.2.2.2)
        (pg (R.l - 1) (descs R)[idx].2.2.2.2) R.w (descs R)[idx].1 (descs R)[idx].2.1
        (kK R.w (descs R)[idx].2.2.1) ((cols R).getD k (0, 0, 0)) =
        ∑ k ∈ range (cols R).length,
          ((entZ R (descs R)[idx] ((cols R).getD k (0, 0, 0)) : ℤ) : 𝕜) * x k := by
      refine sum_congr rfl fun k _ => ?_
      rw [entZ_cast hb1 hb2, mul_comm]
    rw [this, e]; ring
  intro i j hij t _ ht s _ hs
  rcases consRows_cases R.w R.x R.y i j with hc | hc
  · right
    intro r hr
    exact hD (i, j, Kind.cap r, t, s) (mem_descs hij (by rw [hc]; exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩) ht hs)
  · left
    intro e d he hd hew hdw hcop hh hhh
    refine hD (i, j, Kind.cons e d hh, t, s) (mem_descs hij ?_ ht hs)
    rw [hc, List.mem_flatMap]
    refine ⟨(e, d), ?_, List.mem_map.mpr ⟨hh, List.mem_range.mpr ?_, rfl⟩⟩
    · simp only [coprimePairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
      refine ⟨e, hew, d, hdw, ?_⟩
      rw [if_pos ⟨he, hd, hcop⟩]
    · rw [Nat.sub_sub]; exact hhh

end field

end JSP773.DCheck
