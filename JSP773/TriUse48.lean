import JSP773.TriE2
import JSP773.TriLink48
import JSP773.TriBoundedSound

namespace JSP773.TriLink
open JSP773.DChain JSP773.TriC0 JSP773.TriC1 JSP773.TriC9 JSP773.TriD JSP773.TriE JSP773.TriH

/-- Remaining finite data for each record. No analytic hypothesis. -/
def CheckedMarks (R : SHead) (c : Cert) : Prop :=
  certWFX c = true ∧ sideMarkOK (gridSideF c R.k) = true ∧ sideMarkOK (gridSideG c R.l) = true ∧
  (∃ bnd, bndOK c (gridSideF c R.k) (gridSideG c R.l) bnd = true) ∧
  (marksOKG c (gridSideF c R.k) (gridSideG c R.l) (expandAll true c.shF c.shG (capMax c) c.jets) = true ∨
    BoundedMarks c (gridSideF c R.k) (gridSideG c R.l))

variable {R : SHead} {c : Cert} {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
  {m n : ℕ} {f g : RatFunc 𝕜}

theorem Ready.mark (h : Ready R c) (data : CheckedMarks R c)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    {τ : 𝕜} (fr : RF.OrdGE τ 0 f) (gr : RF.OrdGE τ 0 g)
    (mf : IsMarkG R.k 2 ((R.k : ℤ) + 1) f τ) (mg : IsMarkG R.l 2 ((R.l : ℤ) + 1) g τ) :
    RF.OrdGE τ 0 (JvalG (gridSideF c R.k) (gridSideG c R.l) c f g) := by
  obtain ⟨wx, sf, sg, ⟨b, hb⟩, blk⟩ := data
  rcases blk with blk | blk
  · exact ordGE_JvalG_common_mark c _ _ h.wf wx h.left h.right sf sg b hb _ rfl blk fr gr
      (fun l _ => sub_intCast_ne_zero_of_ordInf hm hf l.1)
      (fun l _ => sub_intCast_ne_zero_of_ordInf hn hg l.1)
      ((isMarkS_gridSideF ..).mpr mf) ((isMarkS_gridSideG ..).mpr mg)
  · exact ordGE_JvalG_bounded c _ _ h.wf wx h.left h.right sf sg b hb blk fr gr
      (fun l _ => sub_intCast_ne_zero_of_ordInf hm hf l.1)
      (fun l _ => sub_intCast_ne_zero_of_ordInf hn hg l.1)
      ((isMarkS_gridSideF ..).mpr mf) ((isMarkS_gridSideG ..).mpr mg)

variable [IsAlgClosed 𝕜]

theorem Ready.one (h : Ready R c) (data : CheckedMarks R c)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cov : (srecLink R).covers m n)
    (fr : ∀ τ, RF.OrdGE τ 0 f) (gr : ∀ τ, RF.OrdGE τ 0 g)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) {δ : 𝕜}
    (match' : ∀ τ, τ ≠ δ → (IsMarkG R.k 2 ((R.k : ℤ) + 1) f τ ↔ IsMarkG R.l 2 ((R.l : ℤ) + 1) g τ)) :
    False :=
  exclusion_onePoleG_grid c R.k R.l R.I R.J h.left h.right h.wf hm hn
    (h.pos hm hn cov).le fr gr hf hg (h.slack hm hn cov) match'
    (fun τ => h.mark data hm hn hf hg (fr τ) (gr τ)) (h.jne hm hn cov hf hg)

theorem Ready.two (h : Ready R c) (data : CheckedMarks R c)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cov : (srecLink R).covers m n)
    (fr : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (gr : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (match' : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkG R.k 2 ((R.k : ℤ) + 1) f τ ↔ IsMarkG R.l 2 ((R.l : ℤ) + 1) g τ)) :
    False :=
  exclusion_twoPoleG_grid c R.k R.l R.I R.J h.left h.right h.wf hm hn
    (h.pos hm hn cov) fr gr hf hg hf0 hg0 (h.slack hm hn cov) match'
    (fun τ hτ => h.mark data hm hn hf hg (fr τ hτ) (gr τ hτ)) (h.jne hm hn cov hf hg)

#check Ready.mark
#print axioms Ready.mark
#check Ready.one
#print axioms Ready.one
#check Ready.two
#print axioms Ready.two
end JSP773.TriLink
