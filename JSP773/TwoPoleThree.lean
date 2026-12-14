import JSP773.TwoPoleNe
import JSP773.DLCount

/-! At (4,3) matching with equal orders forces a conic.
The disjointness in TwoPoleData.infinite rules it out. -/
noncomputable section
open Polynomial Finset JSP773.LCount
namespace JSP773.TwoPoleEq

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem endpoint_values {u v : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hu : 0 < u) (hv : 0 < v) (huv : 4 ≤ u * v)
    {a b c d e f g h : ℤ}
    (ha : a ≤ 2 * m * (4:ℤ)) (hb : b ≤ 2 * m * (4:ℤ)) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : e ≤ 2 * m * (9:ℤ)) (hf : f ≤ 2 * m * (9:ℤ))
    (hg : 2 * (m:ℤ) ≤ g) (hh : 2 * (m:ℤ) ≤ h)
    (hx : (a:ℝ) + b - c - d = 2 * m * u * 8)
    (hy : (e:ℝ) + f - g - h = 2 * m * v * 4) :
    a = 2*m*4 ∧ b = 2*m*4 ∧ e = 2*m*9 ∧ f = 2*m*9 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hu' : u ≤ 1 := le_of_mul_le_mul_left (a := (m:ℝ))
    (by linarith [show (a:ℝ) ≤ 2*m*4 by exact_mod_cast ha,
                  show (b:ℝ) ≤ 2*m*4 by exact_mod_cast hb,
                  show (0:ℝ) ≤ c by exact_mod_cast hc,
                  show (0:ℝ) ≤ d by exact_mod_cast hd]) hp
  have hv' : v ≤ 4 := le_of_mul_le_mul_left (a := (m:ℝ))
    (by linarith [show (e:ℝ) ≤ 2*m*9 by exact_mod_cast he,
                  show (f:ℝ) ≤ 2*m*9 by exact_mod_cast hf,
                  show 2*(m:ℝ) ≤ g by exact_mod_cast hg,
                  show 2*(m:ℝ) ≤ h by exact_mod_cast hh]) hp
  have eu : u = 1 := by nlinarith [mul_le_mul_of_nonneg_left hv' hu.le]
  have ev : v = 4 := by nlinarith
  rw [eu, mul_one] at hx
  rw [ev] at hy
  have hx' : a+b-c-d = 2*(m:ℤ)*8 := by exact_mod_cast hx
  have hy' : e+f-g-h = 2*(m:ℤ)*4*4 := by exact_mod_cast hy
  omega

theorem conic (φ : K →+* ℂ) {m : ℕ} (hm : 1 ≤ m)
    {F G : K[X]} (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (rF : ∀ i, (φ (F.coeff i)).im = 0) (rG : ∀ i, (φ (G.coeff i)).im = 0)
    (hmatch : ∀ τ : K, τ ≠ 0 →
      ((∏ i ∈ Icc (1 : ℕ) 4, (F.eval τ + (i : K) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc (1 : ℕ) 3, (G.eval τ + (j : K) * τ ^ m)) = 0)) :
    Pc F 4 m ^ 2 - C 2 * Pc G 3 m ^ 2 - (X ^ m)^2 = 0 := by
  classical
  let k : ℕ := 4
  let ℓ : ℕ := 3
  set P := Pc F k m with hPdef
  set Q := Pc G ℓ m with hQdef
  obtain ⟨hP, hP0, hPN⟩ := Pc_facts (k := k) hm hF hF0
  obtain ⟨hQ, hQ0, hQN⟩ := Pc_facts (k := ℓ) hm hG hG0
  have fwd := fun τ hτ => (hmatch τ hτ).mp
  have bwd := fun τ hτ => (hmatch τ hτ).mpr
  have hk3 : 3 ≤ k := by norm_num [k]
  have hl3 : 3 ≤ ℓ := by norm_num [ℓ]
  -- the six forward layers and four reverse layers
  have mem1 : ∀ J : ℕ, 3 ≤ J → 1 ∈ Icc 1 J ∧ J ∈ Icc 1 J ∧ (J + 1) / 2 ∈ Icc 1 J ∧
      (J + 2) / 2 ∈ Icc 1 J ∧ 2 ∈ Icc 1 J ∧ J - 1 ∈ Icc 1 J := by
    intro J hJ; simp only [mem_Icc]; omega
  obtain ⟨k1, kk, kr, kmr, k2, km2⟩ := mem1 k hk3
  obtain ⟨l1, ll, ls, lms, -, -⟩ := mem1 ℓ (by omega)
  have gk : ∀ J : ℕ, 3 ≤ J → zz J J = -zz J 1 ∧ zz J ((J + 2) / 2) = -zz J ((J + 1) / 2) ∧
      zz J (J - 1) = -zz J 2 ∧ zz J 1 = (J : ℤ) - 1 ∧ zz J ((J + 1) / 2) = eps J ∧
      zz J 2 = (J : ℤ) - 1 - 2 := by
    intro J hJ; unfold zz eps; omega
  obtain ⟨gk1, gk2, gk3, gk4, gk5, gk6⟩ := gk k hk3
  obtain ⟨gl1, gl2, -, gl4, gl5, -⟩ := gk ℓ (by omega)
  have plain_f := fun i (hi : i ∈ Icc 1 k) => layer_int (G := G) (ℓ := ℓ) hm hF hF0 fwd hi
    (eps ℓ) (((ℓ : ℤ) - 1) ^ 2) (fun _ _ j hj _ => grid_sq hj)
  have plain_b := fun j (hj : j ∈ Icc 1 ℓ) => layer_int (G := F) (ℓ := k) hm hG hG0 bwd hj
    (eps k) (((k : ℤ) - 1) ^ 2) (fun _ _ i hi _ => grid_sq hi)
  obtain ⟨XA, eXA, -, hXA, sXA⟩ := plain_f 1 k1
  obtain ⟨XmA, eXmA, -, hXmA, sXmA⟩ := plain_f k kk
  obtain ⟨Xr, eXr, hXr, -, -⟩ := plain_f _ kr
  obtain ⟨Xmr, eXmr, hXmr, -, -⟩ := plain_f _ kmr
  obtain ⟨YB, eYB, -, hYB, sYB⟩ := plain_b 1 l1
  obtain ⟨YmB, eYmB, -, hYmB, sYmB⟩ := plain_b ℓ ll
  obtain ⟨Ys, eYs, hYs, -, -⟩ := plain_b _ ls
  obtain ⟨Yms, eYms, hYms, -, -⟩ := plain_b _ lms
  -- the real ratios
  have rP := real_Pc φ rF k m
  have rQ := real_Pc φ rG ℓ m
  obtain ⟨ρ1, hρ1, e1, e1'⟩ := ratio_real φ (rQ (2 * m)) (rP (2 * m)) hQN hPN
  obtain ⟨ρ0, hρ0, e0, e0'⟩ := ratio_real φ (rQ 0) (rP 0) hQ0 hP0
  set u : ℝ := ρ1 ^ 2 + ρ0 ^ 2 with hu
  set v : ℝ := (ρ1⁻¹) ^ 2 + (ρ0⁻¹) ^ 2 with hv
  have hcu : φ ((Q.coeff (2 * m) / P.coeff (2 * m)) ^ 2 + (Q.coeff 0 / P.coeff 0) ^ 2) = u := by
    rw [map_add, map_pow, map_pow, e1, e0, hu]; push_cast; ring
  have hcv : φ ((P.coeff (2 * m) / Q.coeff (2 * m)) ^ 2 + (P.coeff 0 / Q.coeff 0) ^ 2) = v := by
    rw [map_add, map_pow, map_pow, e1', e0', hv]; push_cast; ring
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : 4 ≤ u * v := by
    have ha : 0 < ρ1 ^ 2 := by positivity
    have hb : 0 < ρ0 ^ 2 := by positivity
    have : u * v - 4 = (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by
      rw [hu, hv]; field_simp; ring
    have : 0 ≤ (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by positivity
    linarith
  -- trace identities
  have castneg : ∀ a b : ℤ, b = -a → -((a : ℤ) : K) = ((b : ℤ) : K) := by
    intro a b h; rw [h]; push_cast; ring
  have T1 := trace_pair hm hP hP0 hQ.le (zz k 1 : K) (zz k ((k + 1) / 2) : K)
  rw [castneg _ _ gk1, castneg _ _ gk2, eXA, eXmA, eXr, eXmr] at T1
  have U1 := trace_pair hm hQ hQ0 hP.le (zz ℓ 1 : K) (zz ℓ ((ℓ + 1) / 2) : K)
  rw [castneg _ _ gl1, castneg _ _ gl2, eYB, eYmB, eYs, eYms] at U1
  have T1r := to_real φ hcu T1
  have U1r := to_real φ hcv U1
  rw [gk4, gk5] at T1r
  rw [gl4, gl5] at U1r
  have ek : ((eps k : ℤ) : ℝ) ^ 2 = (eps k : ℝ) := by exact_mod_cast eps_sq k
  have el : ((eps ℓ : ℤ) : ℝ) ^ 2 = (eps ℓ : ℝ) := by exact_mod_cast eps_sq ℓ
  rw [ek] at T1r
  rw [el] at U1r
  push_cast at T1r U1r

  norm_num [k, ℓ, eps] at hXA hXmA hXr hXmr hYB hYmB hYs hYms T1r U1r
  obtain ⟨ea,eb,ee,ef⟩ := endpoint_values hm hu0 hv0 huv hXA hXmA hXr hXmr
    hYB hYmB hYs hYms T1r U1r
  have xa := sXA (by norm_num [k, ℓ]; exact ea)
  have xb := sXmA (by norm_num [k, ℓ]; exact eb)
  have ya := sYB (by norm_num [k, ℓ]; exact ee)
  have yb := sYmB (by norm_num [k, ℓ]; exact ef)
  have hEq := marksL_eq_of_matching hm hm hF hG hF0 hG0 hmatch
  obtain ⟨-, -, hc⟩ := extremalL_of_eq hm hm hG hF hG0 hF0 (by decide) hEq.symm (by simp)
  change P ^ 2 - C 2 * Q ^ 2 - (X ^ m)^2 = 0
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (marksL G m 3)
  · intro t ht
    have ht0 := ne_zero_of_mem_marksL hm hG hG0 ht
    obtain ⟨i,hi,hi'⟩ := (mem_marksL hm hF).1 (hEq.symm ▸ ht : t ∈ marksL F m 4)
    obtain ⟨j,hj,hj'⟩ := (mem_marksL hm hG).1 ht
    have hroot : ∀ (R : K[X]) (d a : ℕ), R.natDegree = 2*m → R.eval t + a * t ^ m = 0 →
        t ∈ (lay (Pc R d m) m (zz d a : K)).roots := by
      intro R d a hR he
      have hdeg : (Pc R d m).natDegree = 2*m := by
        have h2 : (C (2:K)*R).natDegree = 2*m := by rw [natDegree_C_mul (by norm_num), hR]
        rw [Pc, natDegree_add_eq_left_of_natDegree_lt, h2]
        rw [h2]; exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ m) (by omega)
      have hn : lay (Pc R d m) m (zz d a : K) ≠ 0 := by
        intro hz; have hh := lay_natDegree hm hdeg (zz d a : K)
        rw [hz, natDegree_zero] at hh; omega
      rw [mem_roots hn, IsRoot]
      simp only [lay, Pc, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, zz]
      push_cast
      linear_combination 2 * he
    have hx := hroot F 4 i hF hi'
    have hy := hroot G 3 j hG hj'
    have px := (transfer hm hF0 fwd hi hx).2.1
    have py := (transfer hm hG0 bwd hj hy).2.1
    have xy : (P.eval t / t ^ m)^2 - 2*(Q.eval t / t ^ m)^2 - 1 = 0 := by
      change P.eval t / t ^ m = _ at px
      change Q.eval t / t ^ m = _ at py
      rw [mem_Icc] at hi hj
      rcases show i=1 ∨ i=4 ∨ (i=2 ∨ i=3) by omega with rfl|rfl|hi2
      · rw [xa t hx, px]; norm_num [k, ℓ, zz]
      · rw [xb t hx, px]; norm_num [k, ℓ, zz]
      · rcases show j=1 ∨ j=3 ∨ j=2 by omega with rfl|rfl|rfl
        · rw [ya t hy, py]; norm_num [k, ℓ, zz]
        · rw [yb t hy, py]; norm_num [k, ℓ, zz]
        · rw [px, py]; rcases hi2 with rfl|rfl <;> norm_num [zz]
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    field_simp at xy
    linear_combination xy
  · rw [hc]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [max_lt_iff, natDegree_pow, natDegree_X_pow]
    refine ⟨lt_of_le_of_lt (natDegree_sub_le _ _) ?_, by omega⟩
    rw [max_lt_iff, natDegree_pow, natDegree_C_mul (by norm_num), natDegree_pow, hP, hQ]
    omega

end JSP773.TwoPoleEq

namespace JSP773
open OAI.NumberTheory.Vojta.Unbounded.Four TwoPoleEq

theorem twoPole_ne_three {k : ℕ} (hk : 3 < k) (D : TwoPoleData k 3) : D.m ≠ D.n := by
  classical
  have : CharZero K := RingHom.charZero TwoPoleNe.ψ
  intro he
  have hm := D.m_pos
  have hG : D.G.natDegree = 2 * D.m := by rw [D.degG, he]
  have lb := lower_bound_of_matching hm (le_trans hm D.m_le) D.degF D.degG D.F0 D.G0 D.matching
  rw [← he] at lb
  have hk4 : k = 4 := by have := Nat.le_of_mul_le_mul_right lb hm; omega
  subst k
  have match' := D.matching
  rw [← he] at match'
  have hc := conic TwoPoleNe.ψ hm D.degF hG D.F0 D.G0 D.realF D.realG match'
  obtain ⟨t, ht, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  rw [← he] at hy
  have hz := congrArg (eval t) hc
  simp only [Pc, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_zero, eval_X, hx, hy] at hz
  have eq : ((2*(x:K)+5)^2 - 2*(2*(y:K)+4)^2 - 1) * (t^D.m)^2 = 0 := by
    push_cast at hz
    linear_combination hz
  have h := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ (pow_ne_zero _ ht))
  have h' : (2*(x:ℤ)+5)^2 - 2*(2*(y:ℤ)+4)^2 - 1 = 0 := by exact_mod_cast h
  have hxy' : (x:ℤ)+4 ≤ y := by exact_mod_cast hxy
  nlinarith [show (0:ℤ) ≤ x by positivity, show (0:ℤ) ≤ y by positivity]

theorem twoPole_ne_of_three {k ℓ : ℕ} (hl : 3 ≤ ℓ) (hk : ℓ < k) (D : TwoPoleData k ℓ) :
    D.m ≠ D.n := by
  rcases hl.eq_or_lt with rfl | h
  · exact twoPole_ne_three hk D
  · exact twoPole_ne_of_four h hk D

end JSP773
