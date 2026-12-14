import JSP773.DTwoLinks
import JSP773.TriMark121
import JSP773.TriUse48
import JSP773.TriMark026

noncomputable section
namespace JSP773.TriLink
open Polynomial JSP773.DChain JSP773.DSec1 JSP773.DFiniteSlope JSP773.TriC0
open JSP773.TriC7 JSP773.TriC9 OAI.NumberTheory.Vojta.Unbounded.Four
open JSP773.Cert

private def preP (k : ℕ) (f : ℂ[X]) : ℂ[X] :=
  C (-(1/2 : ℂ)) * f - C (((k : ℂ) + 1) / 2)

private lemma preP_deg (k : ℕ) (f : ℂ[X]) : (preP k f).natDegree = f.natDegree := by
  rw [preP, natDegree_sub_C, natDegree_C_mul (by norm_num)]

private def toP (k : ℕ) (f : ℂ[X]) := coordP 2 ((k : ℤ)+1) (preP k f)

private lemma toP_inf (k : ℕ) (f : ℂ[X]) : RF.ordInf (toP k f) = -(f.natDegree : ℤ) := by
  rw [toP, coordP, RF.ordInf_ofPoly, natDegree_add_C, natDegree_C_mul (by norm_num), preP_deg]

private lemma toP_marks {k : ℕ} (hk : 1 ≤ k) {f : ℂ[X]} (hf : 1 ≤ f.natDegree) (τ : ℂ) :
    IsMarkG k 2 ((k : ℤ)+1) (toP k f) τ ↔ τ ∈ marksP (pg (k-1)) f (k-1+1) := by
  have hp : 1 ≤ (preP k f).natDegree := by rwa [preP_deg]
  rw [toP, isMarkG_coordP (by norm_num) hp, Finset.prod_eq_zero_iff, mem_marksP hf]
  simp only [Finset.mem_Icc, preP, eval_sub, eval_mul, eval_C, pg, Nat.cast_sub hk, Nat.cast_one]
  constructor
  · rintro ⟨i, ⟨hi, hi'⟩, he⟩
    refine ⟨i-1, by omega, ?_⟩
    rw [Nat.cast_sub hi, Nat.cast_one]
    linear_combination -2 * he
  · rintro ⟨i, hi, he⟩
    refine ⟨i+1, ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -(1/2 : ℂ) * he

variable {R : SHead} {c : Cert}

theorem Ready.small (h : Ready R c) (data : CheckedMarks R c) (hk : 1 ≤ R.k) (hl : 1 ≤ R.l) :
    SmallIdExcl ℂ R := by
  intro f g hf hg δ match' cov
  refine h.one (f := toP R.k f) (g := toP R.l g) data hf hg cov (fun τ => RF.OrdGE.ofPoly τ _) (fun τ => RF.OrdGE.ofPoly τ _)
    (toP_inf R.k f) (toP_inf R.l g) (δ := δ) ?_
  intro τ ht
  rw [toP_marks hk hf, toP_marks hl hg]
  exact ⟨fun a => Classical.byContradiction fun b => ht (match' τ (.inl ⟨a,b⟩)),
         fun b => Classical.byContradiction fun a => ht (match' τ (.inr ⟨b,a⟩))⟩

private lemma toL_info {m : ℕ} (hm : 1 ≤ m) {F : K[X]} (h0 : F.eval 0 ≠ 0)
    (hd : F.natDegree = 2*m) (s : ℤ) :
    (∀ τ : K, τ ≠ 0 → RF.OrdGE τ 0 (coordL 2 s m F)) ∧
    RF.ordInf (coordL 2 s m F) = -(m : ℤ) ∧ RF.ordAt 0 (coordL 2 s m F) = -(m : ℤ) := by
  let P := C (2 : K)*F + C ((s : K)-2)*X^m
  have he : coordL 2 s m F = triL m P := by
    have eqP : C ((2 : ℤ) : K) * F + C (s : K) * X^m = P + C 2 * X^m := by
      unfold P
      rw [map_sub]
      norm_num
      <;> ring
    rw [coordL, triL, eqP]
  have hp : P.eval 0 ≠ 0 := by
    simp [P, zero_pow (by omega : m ≠ 0), h0, two_ne_zero]
  have hd' : P.natDegree = 2*m := by
    have h1 : (C ((s : K)-2)*X^m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (le_of_eq (natDegree_X_pow m))
    have h2 : (C (2 : K)*F).natDegree = 2*m := by rw [natDegree_C_mul (by norm_num), hd]
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
  rw [he]
  exact ⟨fun _ ht => triL_reg hm hp ht, ordInf_triL hm hd', ordAt_triL_zero hm hp⟩

theorem Ready.laurent (h : Ready R c) (data : CheckedMarks R c) :
    TwoLink R.k R.l (srecLink R) := by
  intro D cov
  have hn := D.m_pos.trans D.m_le
  obtain ⟨fr, fi, fz⟩ := toL_info D.m_pos D.F0 D.degF ((R.k : ℤ)+1)
  obtain ⟨gr, gi, gz⟩ := toL_info hn D.G0 D.degG ((R.l : ℤ)+1)
  refine h.two data D.m_pos hn cov fr gr fi gi fz gz ?_
  intro τ ht
  rw [isMarkG_coordL D.m_pos (by norm_num) D.F0 ht, isMarkG_coordL hn (by norm_num) D.G0 ht]
  exact D.matching τ ht

private theorem data26 : CheckedMarks Recs.s26 TriDI026.cert :=
  ⟨TriHTest.wfx, TriHTest.smF, TriHTest.smG, ⟨12, TriHTest.bnd⟩, Or.inl TriHTest.marks⟩

theorem one_s26 : SmallIdExcl ℂ Recs.s26 := ready26.small data26 (by decide) (by decide)
theorem two_s26 : TwoLink 7 3 (srecLink Recs.s26) := ready26.laurent data26

private theorem data121 : CheckedMarks Recs.s121 TriDI121.cert :=
  ⟨TriH121.wfx, TriH121.smF, TriH121.smG, ⟨12, TriH121.bnd⟩, Or.inl TriH121.marks⟩

theorem one_s121 : SmallIdExcl ℂ Recs.s121 := ready121.small data121 (by decide) (by decide)
theorem two_s121 : TwoLink 5 4 (srecLink Recs.s121) := ready121.laurent data121

#check Ready.small
#print axioms Ready.small
#check Ready.laurent
#print axioms Ready.laurent
#check one_s26
#print axioms one_s26
#check two_s26
#print axioms two_s26
#check one_s121
#print axioms one_s121
#check two_s121
#print axioms two_s121
end JSP773.TriLink
end
