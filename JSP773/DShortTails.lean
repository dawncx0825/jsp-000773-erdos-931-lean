import Mathlib.Tactic

/-! Appendix D (10), k ≥ K₀ at ℓ = 5,…,9.
Each chosen list is encoded by the number of layers in each row, starting at
b = (ℓ−1)(w−r) mod 2, in steps of two. All lists have v=0, y=1, x=w−2.
This file proves only the arithmetic inequalities. -/
namespace JSP773.DShortTails

def coeffs (ℓ w : ℕ) (d : List ℕ) : ℤ × ℤ × ℤ :=
  let E := (ℓ+1)/2
  let x := w-2
  let M := d.sum
  let a := (d.zipIdx.map (fun z => ((z.2:ℤ) - x) * z.1)).sum - (E:ℤ)
  let b := (d.zipIdx.map (fun z =>
    let start := ((ℓ-1)*(w-z.2))%2
    ((ℓ:ℤ)-1) * ((w:ℤ)-z.2-1) * z.1 - ((start:ℤ) + z.1)*z.1)).sum
  (a,b,((E + M*x + w*(M*(M-1)/2) : ℕ) : ℤ))

def wins (k N D : ℤ) (c : ℤ × ℤ × ℤ) : Prop :=
  c.2.2 * N < (k-1)*(c.1*N + c.2.1*D)

private theorem liftK {k K N D : ℤ} (hk : K ≤ k) (hK : 1 < K) (hn : 0 ≤ N)
    {c : ℤ × ℤ × ℤ} (hc : 0 ≤ c.2.2) (h : wins K N D c) : wins k N D c := by
  unfold wins at *
  have hp : 0 < c.1*N + c.2.1*D := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hK.le) hle
    linarith [mul_nonneg hc hn]
  exact h.trans_le (mul_le_mul_of_nonneg_right (by omega) hp.le)

theorem cover_5 {k N D : ℤ} (hk : 89 ≤ k) (hn : 0 ≤ N) (hd : 0 < D) :
    wins k N D (coeffs 5 5 [1, 1, 1, 1, 1, 1]) ∨
    wins k N D (coeffs 5 4 [1, 1, 1, 2, 2]) ∨
    wins k N D (coeffs 5 3 [1, 1, 2, 2]) := by
  rw [show coeffs 5 5 [1, 1, 1, 1, 1, 1] = (-6, 30, 96) by decide +kernel]
  rw [show coeffs 5 4 [1, 1, 1, 2, 2] = (0, 5, 101) by decide +kernel]
  rw [show coeffs 5 3 [1, 1, 2, 2] = (2, -6, 54) by decide +kernel]
  have h : wins 89 N D (-6, 30, 96) ∨ wins 89 N D (0, 5, 101) ∨ wins 89 N D (2, -6, 54) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h | h
  · left; exact liftK hk (by decide) hn (by decide) h
  · right; left; exact liftK hk (by decide) hn (by decide) h
  · right; right; exact liftK hk (by decide) hn (by decide) h

theorem cover_6 {k N D : ℤ} (hk : 84 ≤ k) (hn : 0 ≤ N) (hd : 0 < D) :
    wins k N D (coeffs 6 4 [2, 1, 2, 1, 2]) ∨
    wins k N D (coeffs 6 4 [1, 1, 2, 1, 2]) ∨
    wins k N D (coeffs 6 3 [1, 2, 2, 2]) := by
  rw [show coeffs 6 4 [2, 1, 2, 1, 2] = (-3, 24, 131) by decide +kernel]
  rw [show coeffs 6 4 [1, 1, 2, 1, 2] = (-1, 12, 101) by decide +kernel]
  rw [show coeffs 6 3 [1, 2, 2, 2] = (2, -6, 73) by decide +kernel]
  have h : wins 84 N D (-3, 24, 131) ∨ wins 84 N D (-1, 12, 101) ∨ wins 84 N D (2, -6, 73) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h | h
  · left; exact liftK hk (by decide) hn (by decide) h
  · right; left; exact liftK hk (by decide) hn (by decide) h
  · right; right; exact liftK hk (by decide) hn (by decide) h

theorem cover_7 {k N D : ℤ} (hk : 80 ≤ k) (hn : 0 ≤ N) (hd : 0 < D) :
    wins k N D (coeffs 7 3 [2, 2, 2, 2]) ∨
    wins k N D (coeffs 7 3 [2, 2, 2, 3]) := by
  rw [show coeffs 7 3 [2, 2, 2, 2] = (0, 8, 96) by decide +kernel]
  rw [show coeffs 7 3 [2, 2, 2, 3] = (2, -3, 121) by decide +kernel]
  have h : wins 80 N D (0, 8, 96) ∨ wins 80 N D (2, -3, 121) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · left; exact liftK hk (by decide) hn (by decide) h
  · right; exact liftK hk (by decide) hn (by decide) h

theorem cover_8 {k N D : ℤ} (hk : 85 ≤ k) (hn : 0 ≤ N) (hd : 0 < D) :
    wins k N D (coeffs 8 4 [2, 1, 2, 1, 2]) ∨
    wins k N D (coeffs 8 3 [2, 2, 2, 3]) := by
  rw [show coeffs 8 4 [2, 1, 2, 1, 2] = (-4, 40, 132) by decide +kernel]
  rw [show coeffs 8 3 [2, 2, 2, 3] = (2, -4, 121) by decide +kernel]
  have h : wins 85 N D (-4, 40, 132) ∨ wins 85 N D (2, -4, 121) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · left; exact liftK hk (by decide) hn (by decide) h
  · right; exact liftK hk (by decide) hn (by decide) h

theorem cover_9 {k N D : ℤ} (hk : 87 ≤ k) (hn : 0 ≤ N) (hd : 0 < D) :
    wins k N D (coeffs 9 4 [2, 2, 2, 2, 2]) ∨
    wins k N D (coeffs 9 3 [2, 2, 3, 3]) := by
  rw [show coeffs 9 4 [2, 2, 2, 2, 2] = (-5, 60, 205) by decide +kernel]
  rw [show coeffs 9 3 [2, 2, 3, 3] = (2, -2, 150) by decide +kernel]
  have h : wins 87 N D (-5, 60, 205) ∨ wins 87 N D (2, -2, 150) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · left; exact liftK hk (by decide) hn (by decide) h
  · right; exact liftK hk (by decide) hn (by decide) h

end JSP773.DShortTails
