import JSP773.Exceptional
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification

/-!
# Stage 3b of JSP-000773: genus-zero parametrisation of an exceptional curve

On a genus-zero curve, choose `t` with a single simple pole at a place `O₂`. A function regular
away from `O₂` is a polynomial in `t`; a function regular away from `O₁, O₂` becomes a polynomial in
`t` after multiplying by a power of `t - a`, where `a` is the value of `t` at `O₁`.
For an exceptional curve the coordinates `f = x - 1`, `g = y - 1` are of this form.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

local notation "Cf" => algebraMap K F

/-- A function with poles only at `O`, of order at most `n`, is a polynomial of degree at most `n`
in a function `t` with a simple pole at `O` and no other poles. -/
lemma poly_of_below [DivisorTheory] {O : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} {t : F}
    (ht : Leading O 1 t) : ∀ (n : ℕ) (z : F), Below O n z →
      ∃ p : Polynomial K, p.natDegree ≤ n ∧ Polynomial.aeval t p = z := by
  intro n
  induction n with
  | zero =>
    intro z hz
    obtain ⟨a, rfl⟩ := constant_of_reg hz.reg_all
    exact ⟨Polynomial.C a, by simp, by simp⟩
  | succ n ih =>
    intro z hz
    have hl : Leading O (n + 1) (t ^ (n + 1)) := by
      simpa using ht.pow (n + 1)
    obtain ⟨c, hc⟩ := hz.cancel hl
    obtain ⟨p, hp, hpz⟩ := ih _ hc
    refine ⟨p + Polynomial.C c * Polynomial.X ^ (n + 1), ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (hp.trans (Nat.le_succ n)) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · simp [hpz]

/-- Functions regular away from two places, after clearing the pole at `O₁`. -/
lemma laurent_of_reg [DivisorTheory] {O₁ O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place F}
    (hne : O₁ ≠ O₂) {t : F} (ht : Leading O₂ 1 t) (z : F)
    (hz : ∀ P, P ≠ O₁ → P ≠ O₂ → P.Reg z) :
    ∃ m : ℕ, ∃ p : Polynomial K, Polynomial.aeval t p = z * (t - Cf (O₁.res t)) ^ m := by
  have hreg1 : O₁.Reg t := ht.reg hne
  have hvan : O₁.Van (t - Cf (O₁.res t)) := (O₁.res_eq_iff hreg1).mp rfl
  have hu0 : t - Cf (O₁.res t) ≠ 0 := by
    intro h
    have := (ht.nonconstant one_pos)
    exact this ⟨O₁.res t, (sub_eq_zero.mp h).symm⟩
  have hu1 : 1 ≤ O₁.ord (t - Cf (O₁.res t)) := (O₁.van_iff hu0).mp hvan
  set u := t - Cf (O₁.res t)
  by_cases hz0 : z = 0
  · exact ⟨0, 0, by simp [hz0]⟩
  set m := (-O₁.ord z).toNat
  have hw0 : z * u ^ m ≠ 0 := mul_ne_zero hz0 (pow_ne_zero _ hu0)
  have hwreg : ∀ P, P ≠ O₂ → P.Reg (z * u ^ m) := by
    intro P hP
    by_cases h1 : P = O₁
    · subst h1
      show 0 ≤ P.ord (z * u ^ m)
      rw [P.ord_mul hz0 (pow_ne_zero _ hu0), P.ord_pow]
      have : (m : ℤ) ≥ -P.ord z := by simp [m]
      nlinarith
    · exact P.reg_mul (hz P h1 hP) (P.reg_pow (P.reg_sub (ht.reg hP) (P.reg_algebraMap _)) m)
  set N := (-O₂.ord (z * u ^ m)).toNat
  have hb : Below O₂ N (z * u ^ m) :=
    ⟨by have := Int.self_le_toNat (-O₂.ord (z * u ^ m)); omega, fun {P} hP => hwreg P hP⟩
  obtain ⟨p, -, hp⟩ := poly_of_below ht N _ hb
  exact ⟨m, p, hp⟩

lemma three_le_ncard {α : Type*} {S : Set α} (hS : S.Finite) {a b c : α} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.ncard := by
  classical
  have hsub : (({a, b, c} : Finset α) : Set α) ⊆ S := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub hS
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_pair hbc] at this
  exact this

/-- **Stage 3b.** On an exceptional curve, both coordinates become polynomials in a degree-one
function `t` after multiplying by a common power of `t - a`. -/
theorem exceptional_param (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (s : Curve)
    (h : Exceptional k ℓ s) :
    genus s.Fn = 0 ∧ ∃ (O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) (t : s.Fn),
      O₂ ∈ poleSet (uf s) (vf s) ∧ Leading O₂ 1 t ∧ ∃ (a : K) (m : ℕ) (pf pg : Polynomial K),
        Polynomial.aeval t pf = uf s * (t - algebraMap K s.Fn a) ^ m ∧
        Polynomial.aeval t pg = vf s * (t - algebraMap K s.Fn a) ^ m ∧
        ((poleSet (uf s) (vf s) = {O₂} ∧ m = 0) ∨
          ∃ O₁, O₁ ≠ O₂ ∧ poleSet (uf s) (vf s) = {O₁, O₂} ∧ O₁.res t = a) := by
  have := functionFieldTheory
  obtain ⟨hg, hcard, hsub, hne⟩ := exceptional_curve_shape k ℓ hk hl s h
  refine ⟨hg, ?_⟩
  set S := poleSet (uf s) (vf s)
  have hMf : (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s))).Finite :=
    marks_finite _
  have hSf : S.Finite := (hMf.sdiff).subset hsub
  have hS2 : S.ncard ≤ 2 := (Set.ncard_le_ncard hsub hMf.sdiff).trans hcard
  obtain ⟨O₂, hO₂⟩ := hne
  have := classification
  obtain ⟨t, htp⟩ := Classification.line hg O₂
  have ht : Leading O₂ 1 t := Leading.of_poles (by exact_mod_cast htp) one_pos
  refine ⟨O₂, t, hO₂, ht, ?_⟩
  have regS : ∀ P, P ∉ S → P.Reg (uf s) ∧ P.Reg (vf s) := by
    intro P hP
    simp only [S, poleSet, Set.mem_setOf_eq, not_or, not_lt] at hP
    exact hP
  by_cases hone : ∀ P ∈ S, P = O₂
  · -- one pole
    have hb : ∀ z : s.Fn, (∀ P, P ∉ S → P.Reg z) → ∃ p : Polynomial K, Polynomial.aeval t p = z := by
      intro z hz
      have hb : Below O₂ (-O₂.ord z).toNat z :=
        ⟨by have := Int.self_le_toNat (-O₂.ord z); omega,
          fun {P} hP => hz P (fun hm => hP (hone P hm))⟩
      obtain ⟨p, -, hp⟩ := poly_of_below ht _ _ hb
      exact ⟨p, hp⟩
    obtain ⟨pf, hpf⟩ := hb (uf s) (fun P hP => (regS P hP).1)
    obtain ⟨pg, hpg⟩ := hb (vf s) (fun P hP => (regS P hP).2)
    refine ⟨0, 0, pf, pg, by simp [hpf], by simp [hpg], Or.inl ⟨?_, rfl⟩⟩
    ext P
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h => hone P h, fun h => h ▸ hO₂⟩
  · push Not at hone
    obtain ⟨O₁, hO₁, h12⟩ := hone
    have hin : ∀ P ∈ S, P = O₁ ∨ P = O₂ := by
      intro P hP
      by_contra hc
      push Not at hc
      have := three_le_ncard hSf hO₁ hO₂ hP h12 hc.1.symm hc.2.symm
      omega
    have hz : ∀ z : s.Fn, (∀ P, P ∉ S → P.Reg z) → ∀ P, P ≠ O₁ → P ≠ O₂ → P.Reg z := by
      intro z hz P h1 h2
      exact hz P (fun hm => (hin P hm).elim h1 h2)
    obtain ⟨m₁, p₁, hp₁⟩ := laurent_of_reg h12 ht (uf s) (hz _ (fun P hP => (regS P hP).1))
    obtain ⟨m₂, p₂, hp₂⟩ := laurent_of_reg h12 ht (vf s) (hz _ (fun P hP => (regS P hP).2))
    set a := O₁.res t
    refine ⟨a, m₁ + m₂, p₁ * (Polynomial.X - Polynomial.C a) ^ m₂,
      p₂ * (Polynomial.X - Polynomial.C a) ^ m₁, ?_, ?_, Or.inr ⟨O₁, h12, ?_, rfl⟩⟩
    · simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hp₁]
      ring
    · simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hp₂]
      ring
    · ext P
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => hin P h, fun h => h.elim (fun e => e ▸ hO₁) (fun e => e ▸ hO₂)⟩

end JSP773
