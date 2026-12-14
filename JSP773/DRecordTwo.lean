import JSP773.DTwoLinks
import JSP773.DTwoPoleBridge
import JSP773.DTwoPoleChange

namespace JSP773.DCheck
open JSP773.Comp Finset Polynomial JSP773.DSec1
section field
variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem record_no_relation_two {R : Rec} {S : ℕ} {np qp : List ℕ} (hcert : CertOK R S np qp)
    (hk : 1 ≤ R.k) (hl : 1 ≤ R.l) (hK : R.k - 1 ≤ P) (hL : R.l - 1 ≤ P)
    (hx : 1 ≤ R.x) (hy : 1 ≤ R.y) (hxw : R.x ≤ R.w) (hyw : R.y ≤ R.w)
    (hLd : 0 < R.Ld) (hHd : 0 < R.Hd)
    {r a b : ℕ} (hr : r ≤ R.w) (hpa : (a + (R.k - 1) * r) % 2 = R.u % 2)
    (hpb : (b + (R.l - 1) * (R.w - r)) % 2 = R.v % 2)
    (hI : R.I = ((r : ℤ) - R.x) * ((R.k : ℤ) - 1) - R.x - a)
    (hJ : R.J = ((R.w : ℤ) - r - R.y) * ((R.l : ℤ) - 1) - R.y - b)
    (hs1 : 0 ≤ R.I * R.Ld + R.J * R.Ln) (hs2 : 0 ≤ R.I * R.Hd + R.J * R.Hn)
    (hs3 : 0 < (R.I * R.Ld + R.J * R.Ln) * R.Hd + (R.I * R.Hd + R.J * R.Hn) * R.Ld)
    (hs4 : R.op = false → 0 < R.I * R.Ld + R.J * R.Ln)
    {F G : 𝕜[X]} {m n : ℕ} (hf : 1 ≤ m) (hg : 1 ≤ n)
    (hF : F.natDegree = 2*m) (hG : G.natDegree = 2*n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hlone : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg (R.k-1)) F m (R.k-1+1)).eval τ = 0 ↔
       (gridL (pg (R.l-1)) G n (R.l-1+1)).eval τ = 0))
    (hρL : (R.Ln : ℤ) * m ≤ n * R.Ld)
    (hρH : (n : ℤ) * R.Hd < R.Hn * m)
    (hedge : R.op = true → (R.Ln : ℤ) * m ≠ n * R.Ld) : False := by
  obtain ⟨xs, hxs⟩ := cert_rows (𝕜 := 𝕜) hcert hK hL (r, a, b)
  set Cols := tabCols (r, a, b) (cols R)
  set c := tabC (r, a, b) (cols R) xs
  have hk' : ((R.k - 1 : ℕ) : ℤ) = (R.k : ℤ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  have hl' : ((R.l - 1 : ℕ) : ℤ) = (R.l : ℤ) - 1 := by push_cast [Nat.cast_sub hl]; ring
  have hslack : ∀ p : ℕ × ℕ × ℕ, slackT (R.k - 1) (R.l - 1) m n R.w R.x R.y p =
      (m * R.I + n * R.J) + (m * dX R p + n * dY R p) := by
    intro p; simp only [slackT, dX, dY, hk', hl']; ring
  have hm : (0 : ℤ) < m := by exact_mod_cast hf
  have hedge' : ∀ Δ E : ℤ, (R.op = false → 0 < Δ * R.Ld + E * R.Ln) →
      (R.Ln : ℤ) * m = n * R.Ld → 0 < Δ * R.Ld + E * R.Ln := by
    intro Δ E h he
    cases hop : R.op
    · exact h hop
    · exact absurd he (hedge hop)
  have hs0 : 0 < (m : ℤ) * R.I + n * R.J :=
    endpoint_pos (by exact_mod_cast hLd) (by exact_mod_cast hHd) hm hρH hρL hs1 hs2 hs3
      (hedge' _ _ hs4)
  have hcolpos : ∀ p ∈ cols R, 0 < (m : ℤ) * dX R p + n * dY R p := by
    intro p hp
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := mem_cols hk hl hp
    exact endpoint_pos (by exact_mod_cast hLd) (by exact_mod_cast hHd) hm hρH hρL h1 h2 h3
      (hedge' _ _ h4)
  have hnmem : (r, a, b) ∉ cols R := by
    intro hp
    obtain ⟨-, -, -, -, -, h3, -⟩ := mem_cols hk hl hp
    have e1 : dX R (r, a, b) = 0 := by simp only [dX, hI]; ring
    have e2 : dY R (r, a, b) = 0 := by simp only [dY, hJ]; ring
    rw [e1, e2] at h3; simp at h3
  have hc0 : c (r, a, b) = 1 := by
    simp only [c, tabC, if_true, add_eq_left]
    refine sum_eq_zero fun k hk => ?_
    rw [if_neg]
    intro he
    rw [List.getD_eq_getElem _ _ (mem_range.mp hk)] at he
    exact hnmem (he ▸ List.getElem_mem _)
  have hmemC : ∀ p ∈ Cols, p = (r, a, b) ∨ p ∈ cols R := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_toFinset.mp h)
  refine no_relation_peilin_two (K := R.k - 1) (L := R.l - 1) (u := R.u) (v := R.v)
    (A := Cols.sup (fun p => p.2.1) + 1) (B := Cols.sup (fun p => p.2.2) + 1) hf hg hF hG hF0 hG0 hx hy hxw hyw
    hlone ?_ ?_ ?_ ?_ ?_ hxs ?_ (p₀ := (r, a, b)) (mem_insert_self _ _) (by rw [hc0]; exact one_ne_zero) ?_
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hr
    · exact (mem_cols hk hl h).1
  · intro p hp; exact Nat.lt_succ_of_le (le_sup (f := fun p => p.2.1) hp)
  · intro p hp; exact Nat.lt_succ_of_le (le_sup (f := fun p => p.2.2) hp)
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hpa
    · exact (mem_cols hk hl h).2.1
  · intro p hp
    rcases hmemC p hp with rfl | h
    · exact hpb
    · exact (mem_cols hk hl h).2.2.1
  · intro p hp _
    rw [hslack]
    rcases hmemC p hp with rfl | h
    · have e1 : dX R (r, a, b) = 0 := by simp only [dX, hI]; ring
      have e2 : dY R (r, a, b) = 0 := by simp only [dY, hJ]; ring
      rw [e1, e2]; linarith
    · linarith [hcolpos p h]
  · intro p hp hne _
    rw [hslack, hslack]
    rcases hmemC p hp with h | h
    · exact absurd h hne
    · have e1 : dX R (r, a, b) = 0 := by simp only [dX, hI]; ring
      have e2 : dY R (r, a, b) = 0 := by simp only [dY, hJ]; ring
      rw [e1, e2]; linarith [hcolpos p h]

end field
end JSP773.DCheck

namespace JSP773.DFiniteSlope
open JSP773.Comp JSP773.DChain JSP773.DSec1 JSP773.DCheck

def headerOK (R : Rec) (t : ℕ × ℕ × ℕ) : Bool :=
  let (r,a,b) := t
  decide ((1 ≤ R.k) ∧
    (1 ≤ R.l) ∧
    (R.k - 1 ≤ P) ∧
    (R.l - 1 ≤ P) ∧
    (1 ≤ R.x) ∧
    (1 ≤ R.y) ∧
    (R.x ≤ R.w) ∧
    (R.y ≤ R.w) ∧
    (0 < R.Ld) ∧
    (0 < R.Hd) ∧
    (r ≤ R.w) ∧
    ((a + (R.k - 1) * r) % 2 = R.u % 2) ∧
    ((b + (R.l - 1) * (R.w - r)) % 2 = R.v % 2) ∧
    (R.I = ((r : ℤ) - R.x) * ((R.k : ℤ) - 1) - R.x - a) ∧
    (R.J = ((R.w : ℤ) - r - R.y) * ((R.l : ℤ) - 1) - R.y - b) ∧
    (0 ≤ R.I * R.Ld + R.J * R.Ln) ∧
    (0 ≤ R.I * R.Hd + R.J * R.Hn) ∧
    (0 < (R.I * R.Ld + R.J * R.Ln) * R.Hd + (R.I * R.Hd + R.J * R.Hn) * R.Ld) ∧
    (R.op = false → 0 < R.I * R.Ld + R.J * R.Ln))

def Packed (R : Rec) : Prop := ∃ S np qp, CertOK R S np qp

theorem both_of_packed {R : Rec} {t : ℕ × ℕ × ℕ} (ok : headerOK R t = true)
    (h : Packed R) : RankExcl ℂ R ∧ TwoLink R.k R.l (recLink R) := by
  classical
  obtain ⟨S,np,qp,cert⟩ := h
  obtain ⟨r,a,b⟩ := t
  simp only [headerOK, decide_eq_true_eq] at ok
  obtain ⟨hk,hl,hK,hL,hx,hy,hxw,hyw,hLd,hHd,hr,hpa,hpb,hI,hJ,hs1,hs2,hs3,hs4⟩ := ok
  constructor
  · intro f g hf hg δ lone covers
    obtain ⟨lo,hi,op⟩ := recLink_covers_imp covers
    exact record_no_relation cert hk hl hK hL hx hy hxw hyw hLd hHd hr hpa hpb hI hJ hs1 hs2 hs3 hs4
      hf hg lone lo hi op
  · intro D covers
    obtain ⟨lo,hi,op⟩ := recLink_covers_imp covers
    have hm := D.m_pos
    have hn := hm.trans D.m_le
    have grid := hmatch_pg_of_prod D.matching
    refine record_no_relation_two cert hk hl hK hL hx hy hxw hyw hLd hHd hr hpa hpb hI hJ hs1 hs2 hs3 hs4
      hm hn (toPg_natDegree (k := R.k) hm D.degF) (toPg_natDegree (k := R.l) hn D.degG)
      (toPg_eval_zero hm D.F0) (toPg_eval_zero hn D.G0) ?_ lo hi op
    rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel hl]
    exact grid

theorem two1623 : TwoLink 196 3 (recLink Recs.r1623) :=
  (both_of_packed (R := Recs.r1623) (t := Recs.rt1623) (by decide +kernel) ⟨_, _, _, cert1623⟩).2
#check both_of_packed
#print axioms both_of_packed
#check two1623
#print axioms two1623
end JSP773.DFiniteSlope
