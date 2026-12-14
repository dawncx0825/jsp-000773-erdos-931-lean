import JSP773.DShortTails

/- Arithmetic part of D.3.2 for the shorter thresholds. The four row counts
   specify a fixed list with w=3, x=y=1, v=0. No assertion of minimality. -/
namespace JSP773.DShortTails

def start : ℕ → ℕ
  | 10 => 92
  | 11 => 97
  | 12 => 102
  | 13 => 108
  | 14 => 113
  | 15 => 119
  | 16 => 124
  | 17 => 131
  | 18 => 136
  | 19 => 142
  | 20 => 148
  | 21 => 154
  | 22 => 160
  | 23 => 166
  | 24 => 171
  | 25 => 178
  | 26 => 183
  | 27 => 189
  | 28 => 195
  | 29 => 201
  | 30 => 207
  | _ => 0

def HasList (ℓ : ℕ) (k N D : ℤ) : Prop :=
  ∃ d : List ℕ, d.length = 4 ∧ wins k N D (coeffs ℓ 3 d)

private theorem extend {k K N D : ℤ} (hk : K ≤ k) (hK : 1 < K) (hn : 0 ≤ N)
    {c : ℤ × ℤ × ℤ} (hc : 0 ≤ c.2.2) (h : wins K N D c) : wins k N D c := by
  unfold wins at *
  have hp : 0 < c.1*N + c.2.1*D := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hK.le) hle
    linarith [mul_nonneg hc hn]
  exact h.trans_le (mul_le_mul_of_nonneg_right (by omega) hp.le)

private theorem row10 {k N D : ℤ} (hk : 92 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 10*D) : HasList 10 k N D := by
  have e0 : coeffs 10 3 [2, 3, 2, 3] = (1, 6, 150) := by decide +kernel
  have e1 : coeffs 10 3 [2, 3, 3, 3] = (2, 0, 181) := by decide +kernel
  have h : wins 92 N D (1, 6, 150) ∨ wins 92 N D (2, 0, 181) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[2, 3, 2, 3], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[2, 3, 3, 3], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row11 {k N D : ℤ} (hk : 97 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 11*D) : HasList 11 k N D := by
  have e0 : coeffs 11 3 [3, 3, 3, 3] = (0, 24, 216) := by decide +kernel
  have e1 : coeffs 11 3 [3, 3, 3, 4] = (2, 7, 253) := by decide +kernel
  have h : wins 97 N D (0, 24, 216) ∨ wins 97 N D (2, 7, 253) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[3, 3, 3, 3], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[3, 3, 3, 4], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row12 {k N D : ℤ} (hk : 102 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 12*D) : HasList 12 k N D := by
  have e0 : coeffs 12 3 [3, 3, 3, 3] = (0, 24, 216) := by decide +kernel
  have e1 : coeffs 12 3 [3, 3, 3, 4] = (2, 6, 253) := by decide +kernel
  have e2 : coeffs 12 3 [2, 3, 3, 4] = (3, -10, 216) := by decide +kernel
  have h : wins 102 N D (0, 24, 216) ∨ wins 102 N D (2, 6, 253) ∨ wins 102 N D (3, -10, 216) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h | h
  · refine ⟨[3, 3, 3, 3], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[3, 3, 3, 4], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[2, 3, 3, 4], rfl, ?_⟩
    rw [e2]
    exact extend hk (by decide) hn (by decide) h
private theorem row13 {k N D : ℤ} (hk : 108 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 13*D) : HasList 13 k N D := by
  have e0 : coeffs 13 3 [4, 4, 4, 4] = (1, 32, 383) := by decide +kernel
  have e1 : coeffs 13 3 [3, 3, 4, 4] = (2, 10, 294) := by decide +kernel
  have h : wins 108 N D (1, 32, 383) ∨ wins 108 N D (2, 10, 294) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[4, 4, 4, 4], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[3, 3, 4, 4], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row14 {k N D : ℤ} (hk : 113 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 14*D) : HasList 14 k N D := by
  have e0 : coeffs 14 3 [3, 4, 3, 4] = (1, 22, 294) := by decide +kernel
  have e1 : coeffs 14 3 [3, 4, 4, 4] = (2, 14, 337) := by decide +kernel
  have e2 : coeffs 14 3 [3, 4, 4, 5] = (4, -8, 383) := by decide +kernel
  have h : wins 113 N D (1, 22, 294) ∨ wins 113 N D (2, 14, 337) ∨ wins 113 N D (4, -8, 383) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h | h
  · refine ⟨[3, 4, 3, 4], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[3, 4, 4, 4], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[3, 4, 4, 5], rfl, ?_⟩
    rw [e2]
    exact extend hk (by decide) hn (by decide) h
private theorem row15 {k N D : ℤ} (hk : 119 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 15*D) : HasList 15 k N D := by
  have e0 : coeffs 15 3 [4, 4, 4, 4] = (0, 48, 384) := by decide +kernel
  have e1 : coeffs 15 3 [3, 4, 4, 5] = (3, 4, 384) := by decide +kernel
  have h : wins 119 N D (0, 48, 384) ∨ wins 119 N D (3, 4, 384) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[4, 4, 4, 4], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[3, 4, 4, 5], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row16 {k N D : ℤ} (hk : 124 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 16*D) : HasList 16 k N D := by
  have e0 : coeffs 16 3 [4, 5, 4, 5] = (2, 30, 485) := by decide +kernel
  have e1 : coeffs 16 3 [3, 4, 4, 5] = (3, 2, 384) := by decide +kernel
  have h : wins 124 N D (2, 30, 485) ∨ wins 124 N D (3, 2, 384) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[4, 5, 4, 5], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[3, 4, 4, 5], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row17 {k N D : ℤ} (hk : 131 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 17*D) : HasList 17 k N D := by
  have e0 : coeffs 17 3 [5, 5, 5, 5] = (1, 60, 599) := by decide +kernel
  have e1 : coeffs 17 3 [4, 4, 5, 5] = (2, 30, 486) := by decide +kernel
  have h : wins 131 N D (1, 60, 599) ∨ wins 131 N D (2, 30, 486) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[5, 5, 5, 5], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[4, 4, 5, 5], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row18 {k N D : ℤ} (hk : 136 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 18*D) : HasList 18 k N D := by
  have e0 : coeffs 18 3 [4, 5, 4, 5] = (1, 46, 486) := by decide +kernel
  have e1 : coeffs 18 3 [4, 5, 5, 6] = (4, 8, 599) := by decide +kernel
  have h : wins 136 N D (1, 46, 486) ∨ wins 136 N D (4, 8, 599) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[4, 5, 4, 5], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[4, 5, 5, 6], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row19 {k N D : ℤ} (hk : 142 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 19*D) : HasList 19 k N D := by
  have e0 : coeffs 19 3 [5, 5, 5, 5] = (0, 80, 600) := by decide +kernel
  have e1 : coeffs 19 3 [4, 5, 5, 6] = (3, 24, 600) := by decide +kernel
  have h : wins 142 N D (0, 80, 600) ∨ wins 142 N D (3, 24, 600) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[5, 5, 5, 5], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[4, 5, 5, 6], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row20 {k N D : ℤ} (hk : 148 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 20*D) : HasList 20 k N D := by
  have e0 : coeffs 20 3 [5, 6, 5, 6] = (2, 58, 725) := by decide +kernel
  have e1 : coeffs 20 3 [4, 5, 5, 6] = (3, 22, 600) := by decide +kernel
  have h : wins 148 N D (2, 58, 725) ∨ wins 148 N D (3, 22, 600) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[5, 6, 5, 6], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[4, 5, 5, 6], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row21 {k N D : ℤ} (hk : 154 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 21*D) : HasList 21 k N D := by
  have e0 : coeffs 21 3 [6, 6, 6, 6] = (1, 96, 863) := by decide +kernel
  have e1 : coeffs 21 3 [5, 5, 6, 6] = (2, 58, 726) := by decide +kernel
  have h : wins 154 N D (1, 96, 863) ∨ wins 154 N D (2, 58, 726) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[6, 6, 6, 6], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[5, 5, 6, 6], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row22 {k N D : ℤ} (hk : 160 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 22*D) : HasList 22 k N D := by
  have e0 : coeffs 22 3 [5, 6, 5, 6] = (1, 78, 726) := by decide +kernel
  have e1 : coeffs 22 3 [5, 6, 6, 7] = (4, 32, 863) := by decide +kernel
  have h : wins 160 N D (1, 78, 726) ∨ wins 160 N D (4, 32, 863) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[5, 6, 5, 6], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[5, 6, 6, 7], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row23 {k N D : ℤ} (hk : 166 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 23*D) : HasList 23 k N D := by
  have e0 : coeffs 23 3 [6, 6, 6, 6] = (0, 120, 864) := by decide +kernel
  have e1 : coeffs 23 3 [5, 6, 6, 7] = (3, 52, 864) := by decide +kernel
  have h : wins 166 N D (0, 120, 864) ∨ wins 166 N D (3, 52, 864) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[6, 6, 6, 6], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[5, 6, 6, 7], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row24 {k N D : ℤ} (hk : 171 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 24*D) : HasList 24 k N D := by
  have e0 : coeffs 24 3 [6, 7, 6, 7] = (2, 94, 1013) := by decide +kernel
  have e1 : coeffs 24 3 [5, 6, 6, 7] = (3, 50, 864) := by decide +kernel
  have h : wins 171 N D (2, 94, 1013) ∨ wins 171 N D (3, 50, 864) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[6, 7, 6, 7], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[5, 6, 6, 7], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row25 {k N D : ℤ} (hk : 178 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 25*D) : HasList 25 k N D := by
  have e0 : coeffs 25 3 [7, 7, 7, 7] = (1, 140, 1175) := by decide +kernel
  have e1 : coeffs 25 3 [6, 6, 7, 7] = (2, 94, 1014) := by decide +kernel
  have h : wins 178 N D (1, 140, 1175) ∨ wins 178 N D (2, 94, 1014) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[7, 7, 7, 7], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[6, 6, 7, 7], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row26 {k N D : ℤ} (hk : 183 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 26*D) : HasList 26 k N D := by
  have e0 : coeffs 26 3 [6, 7, 6, 7] = (1, 118, 1014) := by decide +kernel
  have e1 : coeffs 26 3 [6, 7, 7, 8] = (4, 64, 1175) := by decide +kernel
  have h : wins 183 N D (1, 118, 1014) ∨ wins 183 N D (4, 64, 1175) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[6, 7, 6, 7], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[6, 7, 7, 8], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row27 {k N D : ℤ} (hk : 189 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 27*D) : HasList 27 k N D := by
  have e0 : coeffs 27 3 [7, 7, 7, 7] = (0, 168, 1176) := by decide +kernel
  have e1 : coeffs 27 3 [6, 7, 7, 8] = (3, 88, 1176) := by decide +kernel
  have h : wins 189 N D (0, 168, 1176) ∨ wins 189 N D (3, 88, 1176) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[7, 7, 7, 7], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[6, 7, 7, 8], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row28 {k N D : ℤ} (hk : 195 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 28*D) : HasList 28 k N D := by
  have e0 : coeffs 28 3 [7, 8, 7, 8] = (2, 138, 1349) := by decide +kernel
  have e1 : coeffs 28 3 [6, 7, 7, 8] = (3, 86, 1176) := by decide +kernel
  have h : wins 195 N D (2, 138, 1349) ∨ wins 195 N D (3, 86, 1176) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[7, 8, 7, 8], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[6, 7, 7, 8], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row29 {k N D : ℤ} (hk : 201 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 29*D) : HasList 29 k N D := by
  have e0 : coeffs 29 3 [8, 8, 8, 8] = (1, 192, 1535) := by decide +kernel
  have e1 : coeffs 29 3 [7, 7, 8, 8] = (2, 138, 1350) := by decide +kernel
  have h : wins 201 N D (1, 192, 1535) ∨ wins 201 N D (2, 138, 1350) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[8, 8, 8, 8], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[7, 7, 8, 8], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h
private theorem row30 {k N D : ℤ} (hk : 207 ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ 30*D) : HasList 30 k N D := by
  have e0 : coeffs 30 3 [7, 8, 7, 8] = (1, 166, 1350) := by decide +kernel
  have e1 : coeffs 30 3 [7, 8, 8, 9] = (4, 104, 1535) := by decide +kernel
  have h : wins 207 N D (1, 166, 1350) ∨ wins 207 N D (4, 104, 1535) := by
    unfold wins
    dsimp
    omega
  rcases h with h | h
  · refine ⟨[7, 8, 7, 8], rfl, ?_⟩
    rw [e0]
    exact extend hk (by decide) hn (by decide) h
  · refine ⟨[7, 8, 8, 9], rfl, ?_⟩
    rw [e1]
    exact extend hk (by decide) hn (by decide) h

/-- Rational θ = N / D, with the denominator cleared. -/
theorem tightLists {ℓ : ℕ} (hlo : 10 ≤ ℓ) (hhi : ℓ ≤ 30)
    {k N D : ℤ} (hk : (start ℓ : ℤ) ≤ k) (hn : 0 ≤ N) (hd : 0 < D)
    (ht : N ≤ ℓ * D) : HasList ℓ k N D := by
  interval_cases ℓ
  · exact row10 hk hn hd ht
  · exact row11 hk hn hd ht
  · exact row12 hk hn hd ht
  · exact row13 hk hn hd ht
  · exact row14 hk hn hd ht
  · exact row15 hk hn hd ht
  · exact row16 hk hn hd ht
  · exact row17 hk hn hd ht
  · exact row18 hk hn hd ht
  · exact row19 hk hn hd ht
  · exact row20 hk hn hd ht
  · exact row21 hk hn hd ht
  · exact row22 hk hn hd ht
  · exact row23 hk hn hd ht
  · exact row24 hk hn hd ht
  · exact row25 hk hn hd ht
  · exact row26 hk hn hd ht
  · exact row27 hk hn hd ht
  · exact row28 hk hn hd ht
  · exact row29 hk hn hd ht
  · exact row30 hk hn hd ht

theorem tightLists_of_slope {k ℓ q p : ℕ} (hlo : 10 ≤ ℓ) (hhi : ℓ ≤ 30)
    (hk : start ℓ ≤ k) (hp : 0 < p) (ha : (k-1)*q ≤ ℓ*p) :
    HasList ℓ k (((k-1)*q : ℕ) : ℤ) p :=
  tightLists hlo hhi (by exact_mod_cast hk) (by positivity) (by positivity) (by exact_mod_cast ha)

end JSP773.DShortTails
