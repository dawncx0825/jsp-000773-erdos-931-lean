import JSP773.DStrictThree
import JSP773.TwoPoleThree
import JSP773.DWin31Cut
import JSP773.DGenDataGen
import JSP773.DRank43Thm

/-! Appendix D §4.2. Both pole types share one finite slope table.
Coordinates in the table are (p,q). The two last arguments of RankCert are (q,p).
For ℓ ≥ 31 even the generic column hypothesis disappears. -/
namespace JSP773.DFiniteSlope
open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial Finset JSP773.DSec1 JSP773.DRank43
attribute [local instance] Classical.decEq

def residual (k ℓ : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2*k)) ×ˢ Ico 1 (2*(ℓ-1))).filter fun z =>
    z.2 < z.1 ∧ Nat.Coprime z.1 z.2 ∧ (k-1)*z.2 ≤ z.1*ℓ ∧
    z.1*(ℓ-1) < k*z.2 ∧ 2*z.1*ℓ < 48*z.1 + 12*z.2 + 3*ℓ

/-- An interval of lengths whose entire slope window satisfies (9). -/
def Gap (a b ℓ : ℕ) : Prop :=
  ∀ p q : ℕ, 1 ≤ q → q < p → (a-1)*q ≤ p*ℓ → p*(ℓ-1) < b*q →
    2*p*ℓ < 48*p+12*q+3*ℓ → False

def Generic (k ℓ : ℕ) : Prop :=
  31 ≤ ℓ ∨ Gap k k ℓ ∨ ∃ u v, Erows (k-1) (ℓ-1) u v 3 1 1 < ccount (k-1) (ℓ-1) u v

def Ranked (k ℓ p q : ℕ) : Prop := ∃ u v, RankCert (k-1) (ℓ-1) u v q p

lemma small_of_not_nine {ℓ p q : ℕ} (hl : 31 ≤ ℓ) (hqp : q < p)
    (h9 : 2*p*ℓ < 48*p+12*q+3*ℓ) : q ≤ 39 := by
  by_contra! hh
  have h9' : 2*(p:ℤ)*ℓ < 48*p+12*q+3*ℓ := by exact_mod_cast h9
  nlinarith [mul_nonneg (show (0:ℤ) ≤ 2*p-3 by omega) (show (0:ℤ) ≤ ℓ-31 by omega)]

lemma residual_high {k ℓ p q : ℕ} (hl : 56 ≤ ℓ) (h : (p,q) ∈ residual k ℓ) :
    p = 2 ∧ q = 1 ∧ 2*ℓ-1 ≤ k ∧ k ≤ 2*ℓ+1 := by
  simp only [residual, mem_filter, mem_product, mem_range, mem_Ico] at h
  rcases h with ⟨⟨_, hq, _⟩, hqp, _, ha, hb, h9⟩
  have hp : p = 2 := by
    by_contra! hn
    have hp3 : 3 ≤ p := by omega
    have h9' : 2*(p:ℤ)*ℓ < 48*p+12*q+3*ℓ := by exact_mod_cast h9
    nlinarith [mul_nonneg (show (0:ℤ) ≤ 2*p-3 by omega) (show (0:ℤ) ≤ ℓ-56 by omega)]
  subst p
  have : q = 1 := by omega
  subst q
  omega

private theorem survivor {k ℓ m n : ℕ} (hl : 3 ≤ ℓ) (hk : ℓ < k)
    (hm : 1 ≤ m) (hmn : m < n) (lo : (k-1)*m ≤ ℓ*n) (hi : (ℓ-1)*n < k*m)
    (tower : TowerExclAll (1:K) 1 k ℓ (k-1) (ℓ-1) m n)
    (pe : PeilinExcl K (k-1) (ℓ-1) m n) (hg : Generic k ℓ) :
    ∃ p q, (p,q) ∈ residual k ℓ ∧ n*q = m*p ∧ ¬Ranked k ℓ p q := by
  have hn : 1 ≤ n := by omega
  obtain ⟨p,q,cop,hq,hqp,hp,hr,ha,hb⟩ :=
    DUn.cond1_pq hm hmn (by omega) (by omega) lo hi
  have he : n*q = m*p := by exact_mod_cast hr.symm
  have hl1 : 1 ≤ ℓ := by omega
  have hk1 : 1 ≤ k := by omega
  have hlo : (((k-1:ℕ):ℤ))*m ≤ n*((((ℓ-1:ℕ):ℤ))+1) := by
    rw [← Nat.cast_succ, show (ℓ-1).succ = ℓ by omega, mul_comm (n:ℤ)]
    exact_mod_cast lo
  have hhi : (n:ℤ)*((ℓ-1:ℕ):ℤ) < (((k-1:ℕ):ℤ)+1)*m := by
    rw [← Nat.cast_succ, show (k-1).succ = k by omega, mul_comm (n:ℤ)]
    exact_mod_cast hi
  have h9 : 2*p*ℓ < 48*p+12*q+3*ℓ := by
    by_contra! h
    have h12 : 12 ≤ ℓ := by
      by_contra! hlt
      nlinarith [Nat.mul_le_mul_left (2*p) hlt.le]
    exact excluded_of_cond1_nine_gen hm hn one_ne_zero one_ne_zero
      (Nat.sub_add_cancel hk1) (Nat.sub_add_cancel hl1) hp hq hqp cop h12 hk.le h hr ha hb tower
  have hA : (k-1)*q ≤ p*ℓ := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega] at ha
    exact_mod_cast ha
  have hB : p*(ℓ-1) < k*q := by
    rw [show (ℓ:ℤ)-1 = ((ℓ-1:ℕ):ℤ) by omega] at hb
    exact_mod_cast hb
  have hq2 : q < 2*(ℓ-1) := by
    by_contra! h
    rcases hg with h31 | gap | ⟨u,v,hcount⟩
    · have := small_of_not_nine h31 hqp h9
      omega
    · exact gap p q hq hqp hA hB h9
    · exact cubic_test_gen hm hn pe (by omega) hlo hhi hq cop he h hcount
  have hp2 : p < 2*k := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (ℓ-1))
    calc p*(ℓ-1) < k*q := hB
         _ ≤ k*(2*(ℓ-1)) := Nat.mul_le_mul_left _ hq2.le
         _ = 2*k*(ℓ-1) := by ring
  refine ⟨p,q,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hp2, mem_Ico.mpr ⟨hq,hq2⟩⟩,
    hqp,cop,hA,hB,h9⟩, he, ?_⟩
  rintro ⟨u,v,cert⟩
  exact rank_test_gen hm hn pe (by omega) hlo hhi hq cop he cert

theorem one {k ℓ : ℕ} (hl : 3 ≤ ℓ) (hk : ℓ < k) (hg : Generic k ℓ)
    (cover : ∀ p q, (p,q) ∈ residual k ℓ → ¬Ranked k ℓ p q →
      ∀ D : OnePoleData k ℓ, D.G.natDegree*q = D.F.natDegree*p → False) :
    IsEmpty (OnePoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  let f := -(D.F + C 1)
  let g := -(D.G + C 1)
  have df : f.natDegree = D.F.natDegree := natDegree_neg_add_one _
  have dg : g.natDegree = D.G.natDegree := natDegree_neg_add_one _
  have hf : 1 ≤ f.natDegree := by rw [df]; exact D.degF_pos
  have hn : 1 ≤ g.natDegree := by rw [dg]; exact D.degF_pos.trans D.deg_le
  have hk1 : k-1+1 = k := by omega
  have hl1 : ℓ-1+1 = ℓ := by omega
  obtain ⟨t,lone⟩ := DUn.exists_tstar_marks D.symm_card
  have tower := towerExcl_three hf hn (one_ne_zero (α := K)) one_ne_zero hk1 hl1 lone
  rw [df,dg] at tower
  have pe : PeilinExcl K (k-1) (ℓ-1) D.F.natDegree D.G.natDegree := by
    rw [← df, ← dg, ← DUn.natDegree_two_mul_sub (f := f) ((k-1:ℕ):K),
      ← DUn.natDegree_two_mul_sub (f := g) ((ℓ-1:ℕ):K)]
    refine peilinExcl_of_lone (by rw [DUn.natDegree_two_mul_sub]; exact hf)
      (by rw [DUn.natDegree_two_mul_sub]; exact hn) (tstar := t) ?_
    simp only [show @pg K _ = @DUn.pgL K _ from rfl, hk1, hl1,
      DUn.marksP_pgL hf, DUn.marksP_pgL hn]
    exact lone
  obtain ⟨p,q,h,he,nr⟩ := survivor hl hk D.degF_pos (D.degF_lt_degG hl hk.le)
    D.lower_degree_bound (D.strict_degree_bound hl hk) tower pe hg
  exact cover p q h nr D he

theorem two {k ℓ : ℕ} (hl : 3 ≤ ℓ) (hk : ℓ < k) (hg : Generic k ℓ)
    (cover : ∀ p q, (p,q) ∈ residual k ℓ → ¬Ranked k ℓ p q →
      ∀ D : TwoPoleData k ℓ, D.n*q = D.m*p → False) :
    IsEmpty (TwoPoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  have hm := D.m_pos
  have hn := hm.trans D.m_le
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ ℓ := by omega
  have tower : TowerExclAll (1:K) 1 k ℓ (k-1) (ℓ-1) D.m D.n :=
    towerExcl_three_two hm hn hk1 hl1 (toInt_natDegree hm D.degF)
      (toInt_natDegree hn D.degG) (toInt_eval_zero hm D.F0) (toInt_eval_zero hn D.G0)
      one_ne_zero one_ne_zero (hmatch_int_of_prod D.matching)
  have pe := peilinExcl_two_of_prod hk1 hl1 hm hn D.degF D.degG D.F0 D.G0 D.matching
  obtain ⟨p,q,h,he,nr⟩ := survivor hl hk hm (lt_of_le_of_ne D.m_le (twoPole_ne_of_three hl hk D))
    (LCount.lower_bound_of_matching hm hn D.degF D.degG D.F0 D.G0 D.matching)
    (D.strict_bound_of_three hl hk) tower pe hg
  exact cover p q h nr D he

theorem gap_halves {a b k ℓ : ℕ} (hl : 3 ≤ ℓ) (hk : ℓ < k)
    (lo : a ≤ k) (hi : k ≤ b) (gap : Gap a b ℓ) :
    IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) := by
  have g : Gap k k ℓ := by
    intro p q hq hp ha hb
    exact gap p q hq hp ((Nat.mul_le_mul_right q (Nat.sub_le_sub_right lo 1)).trans ha)
      (hb.trans_le (Nat.mul_le_mul_right q hi))
  have h : ∀ p q, (p,q) ∈ residual k ℓ → False := by
    intro p q hh
    simp only [residual, mem_filter, mem_product, mem_range, mem_Ico] at hh
    rcases hh with ⟨⟨_, hq, _⟩, hqp, _, ha, hb, h9⟩
    exact g p q hq hqp ha hb h9
  exact ⟨one hl hk (.inr (.inl g)) (fun p q hh => (h p q hh).elim),
    two hl hk (.inr (.inl g)) (fun p q hh => (h p q hh).elim)⟩

theorem high_off_diagonal {k ℓ : ℕ} (hl : 56 ≤ ℓ) (hk : ℓ < k)
    (hoff : k < 2*ℓ-1 ∨ 2*ℓ+1 < k) :
    IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) := by
  have h : ∀ p q, (p,q) ∈ residual k ℓ → False := by
    intro p q hh
    obtain ⟨_,_,_,_⟩ := residual_high hl hh
    omega
  exact ⟨one (by omega) hk (.inl (by omega)) (fun p q hh => (h p q hh).elim),
    two (by omega) hk (.inl (by omega)) (fun p q hh => (h p q hh).elim)⟩

end JSP773.DFiniteSlope
