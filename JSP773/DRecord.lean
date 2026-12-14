import JSP773.DRel

/-!
# Appendix D §4.1: one record of `rank-intervals.json` rules out its slope interval

For a record passing `certOk`, and degrees `m = deg f`, `n = deg g` with `ρ = n/m` in the record's
interval (left end included unless `op`), no `f, g` with Peilin's lone-mark property exist.
-/

namespace JSP773.DCheck

open JSP773.Comp

open Finset Polynomial JSP773.DSec1

/-- Positivity of `mΔ + nE` from the values at both ends of the slope interval. -/
lemma endpoint_pos {Δ E m n Ln Ld Hn Hd : ℤ} (hLd : 0 < Ld) (hHd : 0 < Hd) (hm : 0 < m)
    (hα : n * Hd < Hn * m) (hβ : Ln * m ≤ n * Ld) (hlf : 0 ≤ Δ * Ld + E * Ln)
    (hrt : 0 ≤ Δ * Hd + E * Hn) (hsum : 0 < (Δ * Ld + E * Ln) * Hd + (Δ * Hd + E * Hn) * Ld)
    (hedge : Ln * m = n * Ld → 0 < Δ * Ld + E * Ln) : 0 < m * Δ + n * E := by
  have hD0 : 0 < Hn * Ld - Ln * Hd := by nlinarith
  have hid : (m * Δ + n * E) * (Hn * Ld - Ln * Hd) =
      (Δ * Ld + E * Ln) * (Hn * m - n * Hd) + (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := by ring
  have hR : 0 < (Δ * Ld + E * Ln) * (Hn * m - n * Hd) + (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := by
    rcases eq_or_lt_of_le hβ with hb | hb
    · have := hedge hb
      have h1 : 0 < (Δ * Ld + E * Ln) * (Hn * m - n * Hd) := mul_pos this (by linarith)
      have h2 : 0 ≤ (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := mul_nonneg hrt (by linarith)
      linarith
    · have h1 : 0 ≤ (Δ * Ld + E * Ln) * (Hn * m - n * Hd) := mul_nonneg hlf (by linarith)
      have h2 : 0 ≤ (Δ * Hd + E * Hn) * (n * Ld - Ln * m) := mul_nonneg hrt (by linarith)
      rcases eq_or_lt_of_le hlf with h0 | h0
      · have hr0 : 0 < Δ * Hd + E * Hn := by
          rw [← h0] at hsum; nlinarith
        have := mul_pos hr0 (show 0 < n * Ld - Ln * m by linarith)
        linarith
      · have := mul_pos h0 (show 0 < Hn * m - n * Hd by linarith)
        linarith
  rw [← hid] at hR
  exact pos_of_mul_pos_left hR hD0.le

lemma mem_stepList {s x : ℕ} {hi : ℤ} (h : x ∈ stepList s hi) : ∃ t, x = s + 2 * t := by
  unfold stepList at h
  split_ifs at h
  · simp at h
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp h; exact ⟨t, rfl⟩


/-- Slack differences of a column against the specified term (`I`, `J` are its slacks). -/
def dX (R : Rec) (p : ℕ × ℕ × ℕ) : ℤ := ((p.1 : ℤ) - R.x) * ((R.k : ℤ) - 1) - R.x - R.I - p.2.1
def dY (R : Rec) (p : ℕ × ℕ × ℕ) : ℤ :=
  ((R.w : ℤ) - p.1 - R.y) * ((R.l : ℤ) - 1) - R.y - R.J - p.2.2

lemma mem_cols {R : Rec} (hk : 1 ≤ R.k) (hl : 1 ≤ R.l) {p : ℕ × ℕ × ℕ} (hp : p ∈ cols R) :
    p.1 ≤ R.w ∧ (p.2.1 + (R.k - 1) * p.1) % 2 = R.u % 2 ∧
    (p.2.2 + (R.l - 1) * (R.w - p.1)) % 2 = R.v % 2 ∧
    0 ≤ dX R p * R.Ld + dY R p * R.Ln ∧ 0 ≤ dX R p * R.Hd + dY R p * R.Hn ∧
    0 < (dX R p * R.Ld + dY R p * R.Ln) * R.Hd + (dX R p * R.Hd + dY R p * R.Hn) * R.Ld ∧
    (R.op = false → 0 < dX R p * R.Ld + dY R p * R.Ln) := by
  simp only [cols, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hp
  obtain ⟨d, hd, h, hh, g, hg, hif⟩ := hp
  split_ifs at hif with hc
  obtain rfl := Option.some_inj.mp hif
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  obtain ⟨t1, rfl⟩ := mem_stepList hg
  obtain ⟨t2, rfl⟩ := mem_stepList hh
  dsimp only at *
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have eA : ((R.k : ℤ) - 1) * d = (((R.k - 1) * d : ℕ) : ℤ) := by push_cast [Nat.cast_sub hk]; ring
    rw [eA]
    generalize (R.k - 1) * d = z; omega
  · have eB : ((R.l : ℤ) - 1) * ((R.w : ℤ) - d) = (((R.l - 1) * (R.w - d) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hl, Nat.cast_sub (show d ≤ R.w by omega)]; ring
    rw [eB]
    generalize (R.l - 1) * (R.w - d) = z; omega
  · simp only [dX, dY]
    refine ⟨by linarith, by linarith, by linarith, fun hop => ?_⟩
    rcases h4 with h4 | h4
    · rw [hop] at h4; exact absurd h4 (by decide)
    · exact h4

section field

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **One record rules out its slope interval.** If `certOk` passes for the record and the specified
term `(r, a, b)` has slacks `I, J` satisfying the record's endpoint conditions, then no `f, g` with
the lone-mark property and `deg g / deg f` in the interval (left end included unless `op`) exist. -/
theorem record_no_relation {R : Rec} {S : ℕ} {np qp : List ℕ} (hcert : CertOK R S np qp)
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
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧ τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
      (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧ τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar)
    (hρL : (R.Ln : ℤ) * f.natDegree ≤ g.natDegree * R.Ld)
    (hρH : (g.natDegree : ℤ) * R.Hd < R.Hn * f.natDegree)
    (hedge : R.op = true → (R.Ln : ℤ) * f.natDegree ≠ g.natDegree * R.Ld) : False := by
  set m := f.natDegree
  set n := g.natDegree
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
  refine no_relation_peilin (K := R.k - 1) (L := R.l - 1) (u := R.u) (v := R.v)
    (A := Cols.sup (fun p => p.2.1) + 1) (B := Cols.sup (fun p => p.2.2) + 1) hf hg hx hy hxw hyw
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
