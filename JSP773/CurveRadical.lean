import JSP773.CurveImports
import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.TropicalTransfer
import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.AdelicCharges
import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.LocalSlopes

/-!
# Radical of a tuple bounded by the height of the common zeros of two functions

Local lemma for stage 2 of JSP-000773 (Erdős 931). Modelled on
`Four/CurveHeight/Radical.lean` of openai/math (Apache-2.0).

If at a point `P` every finite place charging the radical of `T(P)` makes both `a(P)` and `b(P)`
small, then the radical of `T(P)` is at most the height of `P` with respect to the reduced divisor
of common zeros of `a` and `b`, up to a constant.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [Algebra K F]

open Classical in
/-- Reduced divisor of common zeros of `a` and `b`. -/
def commonZeros (a b : F) : Divisor F :=
  ((divs a).support.filter (fun Q => 0 < Q.ord a ∧ 0 < Q.ord b)).sum (fun Q => Finsupp.single Q 1)

variable [IsCurve F]

lemma commonZeros_apply [FinitenessOfSupport] (a b : F) (ha : a ≠ 0) (Q : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) :
    commonZeros a b Q = if 0 < Q.ord a ∧ 0 < Q.ord b then 1 else 0 := by
  classical
  unfold commonZeros
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases h : 0 < Q.ord a ∧ 0 < Q.ord b
  · have hm : Q ∈ (divs a).support := by
      rw [Finsupp.mem_support_iff, divs_apply]; exact h.1.ne'
    simp [hm, h]
  · simp [h]

lemma commonZeros_nonneg [FinitenessOfSupport] (a b : F) (ha : a ≠ 0) : 0 ≤ commonZeros a b := by
  intro Q
  rw [commonZeros_apply a b ha]
  split <;> simp

lemma gamma_base_none (E : Num) [NumberField E] (v : Emb K) (hv : v.base = none) :
    gamma E v = 0 := by
  rcases v with ⟨_ | p, σ⟩
  · rfl
  · cases hv

lemma slope_le_commonZeros [FinitenessOfSupport] (a b : F) (ha : a ≠ 0) :
    ∃ n : ℕ, -((-divs a) ⊔ (-divs b)) ≤ n • commonZeros a b := by
  refine ⟨(deg ((divs a) ⊔ 0)).toNat, fun Q => ?_⟩
  have hnn : (0 : Divisor F) ≤ (divs a) ⊔ 0 := le_sup_right
  have hc : ((divs a) ⊔ 0) Q ≤ deg ((divs a) ⊔ 0) := coeff_le_deg hnn Q
  have hQ : (divs a) Q ≤ ((divs a) ⊔ 0) Q := by
    rw [Finsupp.sup_apply]; exact le_sup_left
  rw [Finsupp.neg_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, commonZeros_apply a b ha, divs_apply, divs_apply]
  rw [divs_apply] at hQ
  split
  · next h =>
    rw [nsmul_eq_mul, mul_one]
    have := Int.self_le_toNat (deg ((divs a) ⊔ 0))
    have : -max (-Q.ord a) (-Q.ord b) ≤ Q.ord a := by
      rw [neg_le]; exact le_max_left _ _
    omega
  · next h =>
    simp only [smul_zero]
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · have := le_max_left (-Q.ord a) (-Q.ord b); omega
    · have := le_max_right (-Q.ord a) (-Q.ord b); omega

theorem rad_le_commonZeros [RiemannRochBounds] (a b : F) (ha : a ≠ 0)
    {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → F) :
    ∃ (s : Finset F) (C : ℝ), ∀ (P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) (E : Num) [NumberField E],
      (∀ z ∈ s, P.res z ∈ E) →
      (∀ i, P.res (T i) ∈ E) → (∀ i, P.res (T i) ≠ 0) → P.res a ≠ 0 → P.res b ≠ 0 →
      (∀ v : Emb K, v.base ≠ none → charge E (P.res ∘ T) v ≠ 0 →
          v.abv (P.res a) < 1 ∧ v.abv (P.res b) < 1) →
      rad E (P.res ∘ T) ≤ divHt P (commonZeros a b) + C := by
  classical
  set V := commonZeros a b with hVdef
  have hV : 0 ≤ V := commonZeros_nonneg a b ha
  have hL : Tropical (-((-divs a) ⊔ (-divs b))) (-(ld a ⊔ ld b)) :=
    ((ld_tropical a).sup (ld_tropical b)).neg
  obtain ⟨n, hn⟩ := slope_le_commonZeros a b ha
  obtain ⟨c, hc, hub⟩ := hL.compare ((loc_tropical V).nsmul n) hn
  obtain ⟨s1, hs1⟩ := hL.granularity
  obtain ⟨s2, hs2⟩ := (loc_tropical V).granularity
  refine ⟨s1 ∪ s2, Emb.mean K (fun v => |c v|), ?_⟩
  intro P E _ hs hTE hT0 ha0 hb0 hyp
  obtain ⟨lx, ex⟩ := mean_charge E (x := P.res ∘ T) hTE hT0
  have hpt : ∀ v, charge E (P.res ∘ T) v ≤ (loc P V + fun v => |c v|) v := by
    intro v
    have hl0 : 0 ≤ loc P V v := loc_nonneg P hV v
    show charge E (P.res ∘ T) v ≤ loc P V v + |c v|
    by_cases h0 : charge E (P.res ∘ T) v = 0
    · rw [h0]; exact add_nonneg hl0 (abs_nonneg _)
    by_cases hbn : v.base = none
    · have := charge_le E (P.res ∘ T) v
      rw [gamma_base_none E v hbn] at this
      exact this.trans (add_nonneg hl0 (abs_nonneg _))
    obtain ⟨h1, h2⟩ := hyp v hbn h0
    have hLv : (-(ld a ⊔ ld b)) P v = -(max (ld a P v) (ld b P v)) := rfl
    have hla : ld a P v < 0 := Real.log_neg (v.abv.pos ha0) h1
    have hlb : ld b P v < 0 := Real.log_neg (v.abv.pos hb0) h2
    have hLpos : 0 < (-(ld a ⊔ ld b)) P v := by
      rw [hLv, neg_pos]; exact max_lt hla hlb
    have hg : gamma E v ≤ (-(ld a ⊔ ld b)) P v :=
      hs1 P E (fun z hz => hs z (Finset.mem_union_left _ hz)) v hLpos
    have hch := charge_le E (P.res ∘ T) v
    by_cases hlp : 0 < loc P V v
    · have := hs2 P E (fun z hz => hs z (Finset.mem_union_right _ hz)) v hlp
      linarith [abs_nonneg (c v)]
    · have hle : loc P V v ≤ 0 := not_lt.mp hlp
      have hu := hub P v
      have e : (n • fun Q => loc Q V) P v = n • loc P V v := by simp
      rw [e] at hu
      have : n • loc P V v ≤ 0 := nsmul_nonpos hle n
      linarith [le_abs_self (c v)]
  have hmono := Emb.mean_mono lx (((loc_tropical V).light P).add hc.abs) hpt
  rw [ex] at hmono
  exact hmono.trans (le_of_eq (map_add (Emb.mean K) (loc P V) (fun v => |c v|)))

end JSP773
