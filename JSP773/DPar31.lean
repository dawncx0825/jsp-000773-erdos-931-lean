import JSP773.DArith31
import JSP773.DFinal31
import JSP773.DThm31

/-!
# Appendix D §3.1: the parity refinement and the weighted use of the cut

The manuscript's §3.1 does **not** push the cut (8) down uniformly by `3(s₀-1)`.  It uses (8)
once, at the term of the least-slack group's top row with the largest `a`, and pays the margin
with the weight `3a/(2p)` that (8) already carries:

*"In the highest row of its least-slack group the largest `a` is at least `2p(s-1)`, so (8)
supplies precisely the required strict inequality."*

Two ingredients are needed and are proved here.

* `shift_coeff_diag` — a Taylor shift's `r`-th coefficient at `(a', b')` is the box entry's own
  whenever every strictly dominating entry has vanishing `r`-th coefficient.  This is what makes
  the maximal column of `Sset` lie in the support of the shifted family, hence `E₀` equal to the
  maximum of `expo` over `Sset`, hence (with `expo_eq_imp`) every maximal monomial of the support
  equal to its own dominating column: the group sits inside `Sset`, and so inside one parity class.
* `slice_card_le_sub_parity2` — with **both** parities fixed the columns of one row of a level set
  are `2p` apart, for every `p` (the odd-`p` version `slice_card_le_sub_parity` needs only the
  first parity).  Peilin's own argument: both differences are even, `a - a' = 2u`,
  `b' - b = 2v`, and `q u = p v` forces `p ∣ u`.

`DCut31.lean` is read-only.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace JSP773.DPar

open Finset Polynomial JSP773.DSec1 JSP773.DFinal JSP773.DThm

variable {𝕜 : Type*} [Field 𝕜]

/-! ### The diagonal coefficient of a Taylor shift -/

/-- The coefficients of a one-variable Taylor shift. -/
lemma shiftX_coeff (S : ℕ → 𝕜[X]) (t : 𝕜) (A a' r : ℕ) :
    (shiftX S t A a').coeff r
      = ∑ a ∈ range A, (a.choose a' : 𝕜) * t ^ (a - a') * (S a).coeff r := by
  rw [shiftX, finsetSum_coeff]
  exact Finset.sum_congr rfl fun a _ => by rw [Polynomial.coeff_C_mul]

/-- **The diagonal coefficient of a Taylor shift.**  If every strictly dominating box entry has
vanishing `r`-th coefficient, the shift's `r`-th coefficient at `(a', b')` is the entry's own. -/
lemma shift_coeff_diag (R' : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) {A B a' b' r : ℕ}
    (ha' : a' < A) (hb' : b' < B)
    (h : ∀ a b, a < A → b < B → a' ≤ a → b' ≤ b → (a, b) ≠ (a', b') → (R' a b).coeff r = 0) :
    (shift R' t₁ t₂ A B a' b').coeff r = (R' a' b').coeff r := by
  classical
  rw [shift, finsetSum_coeff, Finset.sum_eq_single a']
  · rw [finsetSum_coeff, Finset.sum_eq_single b']
    · simp
    · intro b hb hne
      rw [Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge b b' with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · rw [h a' b ha' (Finset.mem_range.1 hb) le_rfl hge (by simp [hne]), mul_zero]
    · intro hcon
      exact absurd (Finset.mem_range.2 hb') hcon
  · intro a ha hne
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_C_mul]
    rcases Nat.lt_or_ge a a' with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt]; simp
    · rcases Nat.lt_or_ge b b' with hlt2 | hge2
      · rw [Nat.choose_eq_zero_of_lt hlt2]; simp
      · rw [h a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hge hge2
          (by simp [hne]), mul_zero]
  · intro hcon
    exact absurd (Finset.mem_range.2 ha') hcon

/-! ### The spacing `2p` from the two parities -/

/-- The integer core of the spacing: `m x = n y` with `m P = n Q` and `P, Q` coprime forces
`P ∣ x`. -/
lemma dvd_of_weight_eq {m n P Q : ℕ} (hn : 1 ≤ n) (hPQ : Nat.Coprime P Q)
    (hρ : (m : ℤ) * P = (n : ℤ) * Q) {x y : ℤ} (h : (m : ℤ) * x = (n : ℤ) * y) :
    (P : ℤ) ∣ x := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have key : (n : ℤ) * ((Q : ℤ) * x) = (n : ℤ) * ((P : ℤ) * y) := by
    calc (n : ℤ) * ((Q : ℤ) * x) = ((m : ℤ) * P) * x := by rw [hρ]; ring
      _ = (P : ℤ) * ((m : ℤ) * x) := by ring
      _ = (P : ℤ) * ((n : ℤ) * y) := by rw [h]
      _ = (n : ℤ) * ((P : ℤ) * y) := by ring
  have key' : (Q : ℤ) * x = (P : ℤ) * y := mul_left_cancel₀ (ne_of_gt hn0) key
  have hcop : IsCoprime (P : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hPQ
  exact hcop.dvd_of_dvd_mul_left ⟨y, key'⟩

/-- **Both parities give the spacing `2P`**, for every `P` — no oddness needed. -/
lemma two_mul_dvd_of_weight_eq {m n P Q : ℕ} (hn : 1 ≤ n) (hPQ : Nat.Coprime P Q)
    (hρ : (m : ℤ) * P = (n : ℤ) * Q) {x y : ℤ} (hx : (2 : ℤ) ∣ x) (hy : (2 : ℤ) ∣ y)
    (h : (m : ℤ) * x = (n : ℤ) * y) : ((2 * P : ℕ) : ℤ) ∣ x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have h' : (m : ℤ) * u = (n : ℤ) * v := by linarith
  obtain ⟨c, hc⟩ := dvd_of_weight_eq hn hPQ hρ h'
  exact ⟨c, by push_cast; rw [hc]; ring⟩

/-- **One row of a level set, in one parity class, is `2P` apart.**  The two parity hypotheses are
`clsX` and `clsY` at a fixed `r`. -/
theorem slice_card_le_sub_parity2 {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q)
    {E r : ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)
    (hparX : ∀ z ∈ T, ∀ z' ∈ T, z.1 % 2 = z'.1 % 2)
    (hparY : ∀ z ∈ T, ∀ z' ∈ T, z.2.1 % 2 = z'.2.1 % 2) :
    T.card ≤ (A₀ - 1) / (2 * P) + 1 := by
  -- `0 < P` is not a hypothesis: `Nat.Coprime P Q` with `m P = n Q` and `1 ≤ n` forces it
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with hP0 | hP0
    · exfalso
      have hQ1 : Q = 1 := by
        have hgcd := hPQ
        unfold Nat.Coprime at hgcd
        rw [hP0, Nat.gcd_zero_left] at hgcd
        exact hgcd
      rw [hP0, hQ1] at hρ
      have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      simp at hρ
      omega
    · exact hP0
  obtain ⟨hA, hinj, hw⟩ := slice_data (A₀ := A₀) (B₀ := B₀) hm hn hT
  refine card_le_of_spacing (by omega) hA hinj (fun z hz z' hz' => ?_)
  have hx : ((2 : ℤ)) ∣ ((z.1 : ℤ) - (z'.1 : ℤ)) := by
    have hmod : Nat.ModEq 2 z.1 z'.1 := hparX z hz z' hz'
    exact dvd_sub_comm.1 (Nat.modEq_iff_dvd.1 hmod)
  have hy : ((2 : ℤ)) ∣ ((z'.2.1 : ℤ) - (z.2.1 : ℤ)) := by
    have hmod : Nat.ModEq 2 z'.2.1 z.2.1 := hparY z' hz' z hz
    exact dvd_sub_comm.1 (Nat.modEq_iff_dvd.1 hmod)
  have hmn : (m : ℤ) * ((z.1 : ℤ) - (z'.1 : ℤ)) = (n : ℤ) * ((z'.2.1 : ℤ) - (z.2.1 : ℤ)) := by
    have := hw z hz z' hz'
    linarith
  exact two_mul_dvd_of_weight_eq hn hPQ hρ hx hy hmn

/-! ### The group of maximal exponent sits inside the parity class -/

variable [CharZero 𝕜]

/-- **The wiring of §3.1, with the relation exposed.**  Same statement as
`cond3_of_class_overflow`, plus the relation `g` and the explicit shape of the family, which is
what the parity refinement needs. -/
theorem cond3_of_class_overflow_fam (cA cB : 𝕜) {k ℓ A B u v : ℕ} (hA : 0 < A) (hB : 0 < B)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ g : ℕ × ℕ × ℕ → 𝕜, (∃ p ∈ Sset, g p ≠ 0) ∧
      (∀ a b, (shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b).natDegree ≤ 3) ∧
      (∃ a < A, ∃ b < B, shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b ≠ 0) ∧
      Cond3 (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        cA cB k ℓ A B 3 1 1 := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_colC (cA := cA) (cB := cB) k ℓ u v hu hv hcard
  refine ⟨g, ⟨p, hpS, hgp⟩, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := 4) (by norm_num) Sset g hr a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_three_iff _ cA cB k ℓ A B hA hB]
    intro i hi j hj
    rw [shift_centred, eval_shift_famOf Sset g hbox, ← hrel i hi j hj]
    exact Finset.sum_congr rfl fun q _ => by simp only [colC]

/-- The support of the shifted family is dominated by the columns of the relation, and the
dominating column carries a nonzero coefficient of `g`. -/
lemma supp_shift_famOf {Sset : Finset (ℕ × ℕ × ℕ)} {g : ℕ × ℕ × ℕ → 𝕜} {A B : ℕ} {t₁ t₂ : 𝕜}
    {a b r : ℕ} (hne : (shift (famOf Sset g) t₁ t₂ A B a b).coeff r ≠ 0) :
    ∃ c ∈ Sset, a ≤ c.1 ∧ b ≤ c.2.1 ∧ r = c.2.2 ∧ g c ≠ 0 := by
  classical
  obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
  refine ⟨(a', b', r), ?_, hle1, hle2, rfl, ?_⟩
  · by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)
  · by_contra hz
    refine hne' ?_
    by_cases hmem : (a', b', r) ∈ Sset
    · rw [coeff_famOf Sset g hmem]
      exact hz
    · exact coeff_famOf_eq_zero Sset g hmem

/-- **A column of maximal exponent lies in the support of the shifted family.**  Every strictly
dominating column would have strictly larger exponent, so the Taylor sum collapses to its
diagonal term `g c`. -/
lemma coeff_shift_famOf_max {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Sset : Finset (ℕ × ℕ × ℕ)} {g : ℕ × ℕ × ℕ → 𝕜} {A B : ℕ} (t₁ t₂ : 𝕜)
    (hbox : ∀ q ∈ Sset, q.1 < A ∧ q.2.1 < B)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ Sset) (hg : g c ≠ 0)
    (hmax : ∀ q ∈ Sset, g q ≠ 0 → expo k ℓ m n 3 q ≤ expo k ℓ m n 3 c) :
    (shift (famOf Sset g) t₁ t₂ A B c.1 c.2.1).coeff c.2.2 ≠ 0 := by
  classical
  rw [shift_coeff_diag _ t₁ t₂ (hbox c hc).1 (hbox c hc).2 ?_]
  · rw [coeff_famOf Sset g (by simpa using hc)]
    exact hg
  · intro a b _ _ hge1 hge2 hab
    by_contra hz
    have hmem : (a, b, c.2.2) ∈ Sset := by
      by_contra hmem
      exact hz (coeff_famOf_eq_zero Sset g hmem)
    have hgz : g (a, b, c.2.2) ≠ 0 := by
      rw [coeff_famOf Sset g hmem] at hz
      exact hz
    have h1 := hmax (a, b, c.2.2) hmem hgz
    have h2 : expo k ℓ m n 3 (c.1, c.2.1, c.2.2) ≤ expo k ℓ m n 3 (a, b, c.2.2) :=
      expo_mono k ℓ m n 3 hge1 hge2
    have h3 : expo k ℓ m n 3 (a, b, c.2.2) = expo k ℓ m n 3 (c.1, c.2.1, c.2.2) := by
      have : expo k ℓ m n 3 (c.1, c.2.1, c.2.2) = expo k ℓ m n 3 c := by
        congr 1
      omega
    obtain ⟨he1, he2⟩ := expo_eq_imp hm hn hge1 hge2 h3.symm
    exact hab (by rw [he1, he2])


/-! ### The spacing bound at the top row

With the group inside `Sset` the parity hypotheses apply to it, so the `a`-coordinates of one row
are congruent mod `2P`; the largest of them is therefore at least `2P` times one less than the
row's size.  This is what replaces the uniform shrink `3 (s₀ - 1)` of `excluded_of_cut_count`:
the cut is paid only at the monomial that actually carries the largest `a`. -/
theorem two_mul_le_max_of_row {k ℓ m n P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) {E r B₀ : ℕ}
    {F : Finset (ℕ × ℕ × ℕ)}
    (hF : ∀ z ∈ F, (z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)
    (hparX : ∀ z ∈ F, ∀ z' ∈ F, z.1 % 2 = z'.1 % 2)
    (hparY : ∀ z ∈ F, ∀ z' ∈ F, z.2.1 % 2 = z'.2.1 % 2)
    {z₀ : ℕ × ℕ × ℕ} (hz₀ : z₀ ∈ F) (hmax : ∀ z ∈ F, z.1 ≤ z₀.1) :
    2 * P * (F.card - 1) ≤ z₀.1 := by
  have h := slice_card_le_sub_parity2 (A₀ := z₀.1 + 1) (B₀ := B₀) (P := P) (Q := Q)
    hm hn hPQ hρ (T := F) (E := E) (r := r)
    (fun z hz => ⟨⟨by have := hmax z hz; omega, (hF z hz).1.1, (hF z hz).1.2⟩, (hF z hz).2⟩)
    hparX hparY
  have h' : F.card ≤ z₀.1 / (2 * P) + 1 := by
    have he : z₀.1 + 1 - 1 = z₀.1 := by omega
    rwa [he] at h
  have h1 : F.card - 1 ≤ z₀.1 / (2 * P) := Nat.sub_le_iff_le_add.2 h'
  calc 2 * P * (F.card - 1) ≤ 2 * P * (z₀.1 / (2 * P)) := Nat.mul_le_mul_left _ h1
    _ = z₀.1 / (2 * P) * (2 * P) := by ring
    _ ≤ z₀.1 := Nat.div_mul_le_self _ _

/-! ### The exclusion argument with the weighted cut

This is `no_relation_three` with the row count `s₀` left free: the caller no longer has to bound
every row of the level box by one number, because the cut is asked for only at the monomial of
the top row with the largest `a`, together with the spacing `2 P (s₀ - 1) ≤ a` that the parity
class supplies.  `dom` is the support of the relation's coefficient function; `hcstar` says that
the `dom`-monomial of largest exponent really does survive the shift, which is what puts the whole
group inside `Sset`. -/
theorem exclusion_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v P Q : ℕ} (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (f.natDegree : ℤ) * P = (g.natDegree : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hmn : f.natDegree ≠ g.natDegree)
    {dom : ℕ × ℕ × ℕ → Prop} {R : ℕ → ℕ → 𝕜[X]}
    (hRdeg : ∀ a b, (R a b).natDegree ≤ 3)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ 3 1 1)
    (hsupp : ∀ a b r, (R a b).coeff r ≠ 0 →
      ∃ c ∈ Sset, a ≤ c.1 ∧ b ≤ c.2.1 ∧ r = c.2.2 ∧ dom c)
    (hcstar : ∃ c ∈ Sset, (R c.1 c.2.1).coeff c.2.2 ≠ 0 ∧
      ∀ q ∈ Sset, dom q → expo k ℓ f.natDegree g.natDegree 3 q
        ≤ expo k ℓ f.natDegree g.natDegree 3 c)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne⟩ := hRne
  obtain ⟨cs, hcsS, hcsne, hcsmax⟩ := hcstar
  -- the support of the relation sits inside the box
  have hbox' : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  have hmemq : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < 3 + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree),
      hmemq _ _ _ (by have := hRdeg a₁ b₁; omega) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := f.natDegree) (n := g.natDegree) (w := 3) R hex
  have hmax : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree 3 (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  -- the group: the monomials of the support with the largest exponent
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree 3 p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < 3 + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree 3 p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
      exact ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx, hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ f.natDegree g.natDegree 3 p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree 3 (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < 3 + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩
  -- **the group lies inside `Sset`**: the largest `dom`-exponent survives the shift, so every
  -- monomial of the group is dominated by a `dom`-monomial of the same exponent, hence equals it
  have hcsE : expo k ℓ f.natDegree g.natDegree 3 cs ≤ E₀ := by
    exact hmax cs.1 cs.2.1 cs.2.2 (by have := hr3 cs hcsS; omega) hcsne
  have hGS : ∀ z ∈ G, z ∈ Sset := by
    rintro ⟨za, zb, zr⟩ hz
    obtain ⟨hzr, hzne, hzE⟩ := hGmem _ hz
    obtain ⟨c, hcS, h1, h2, h3, hdc⟩ := hsupp za zb zr hzne
    have hzc : expo k ℓ f.natDegree g.natDegree 3 (za, zb, zr)
        ≤ expo k ℓ f.natDegree g.natDegree 3 c := by
      have h := expo_mono k ℓ f.natDegree g.natDegree 3 (r := zr) h1 h2
      rwa [show (c.1, c.2.1, zr) = c by rw [h3]] at h
    have hce : expo k ℓ f.natDegree g.natDegree 3 c
        = expo k ℓ f.natDegree g.natDegree 3 (za, zb, zr) := by
      have h4 := hcsmax c hcS hdc
      omega
    obtain ⟨he1, he2⟩ := expo_eq_imp (k := k) (ℓ := ℓ) (w := 3) hf hg h1 h2
      (by rw [← hce]; rw [show (c.1, c.2.1, zr) = c by rw [h3]])
    have hzc2 : (za, zb, zr) = c := by rw [he1, he2, h3]
    rw [hzc2]; exact hcS
  -- the top row of the group, and inside it the monomial with the largest `a`
  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  set F := G.filter (fun p => p.2.2 = p₁.2.2) with hFdef
  have hFmem : ∀ z : ℕ × ℕ × ℕ, z ∈ F ↔ z ∈ G ∧ z.2.2 = p₁.2.2 := by
    intro z; rw [hFdef, Finset.mem_filter]
  have hFne : F.Nonempty := ⟨p₁, (hFmem p₁).2 ⟨hp₁, rfl⟩⟩
  obtain ⟨p₂, hp₂F, hp₂max⟩ := Finset.exists_max_image F (fun p => p.1) hFne
  have hp₂G : p₂ ∈ G := ((hFmem p₂).1 hp₂F).1
  have hp₂r : p₂.2.2 = p₁.2.2 := ((hFmem p₂).1 hp₂F).2
  -- the spacing bound at `p₂`
  have hspace : 2 * P * (F.card - 1) ≤ p₂.1 := by
    refine two_mul_le_max_of_row (k := k) (ℓ := ℓ) (E := E₀) (r := p₁.2.2) (B₀ := B₀)
      hf hg hPQ hPQρ ?_ ?_ ?_ hp₂F hp₂max
    · intro z hz
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      exact ⟨⟨hGB z hzG, (hGmem z hzG).1⟩, hzr, (hGmem z hzG).2.2⟩
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hu z (hGS z hzG)
      have e2 := hu z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hv z (hGS z hzG)
      have e2 := hv z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
  have hFpos : 1 ≤ F.card := Finset.card_pos.2 hFne
  -- condition (3) on the whole double tower
  have hBcol : ∀ p ∈ G, ∀ j : ℕ, p.2.1 + j * (3 + 1 - 1) < widths B₀ 3 1 j := by
    intro p hp j
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j * (3 + 1) = j * 3 + j := by ring
    omega
  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hRdeg
    (fun i => widths_step A₀ 3 1 i) (fun j => widths_step B₀ 3 1 j)
    hlast_three hlastY_three (by rw [widths_zero, widths_zero]; exact hT0)
  -- the cut, paid only at `p₂`
  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + F.card →
      ((i * (3 + 1 - 1) * f.natDegree + j * (3 + 1 - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p₂ := by
    intro i j hj hij
    have heq : ((i * (3 + 1 - 1) * f.natDegree + j * (3 + 1 - 1) * g.natDegree : ℕ) : ℤ)
        = ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ) := by norm_num
    rw [heq]
    exact hwt p₂ (hGS p₂ hp₂G) (F.card - 1) hspace i j (by omega) (by omega)
  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ F.card := by rw [hFdef]
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hf hg
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq h =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h
  have hm0 : ((f.natDegree : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) - 1 ≠ 0 := by
    intro h
    have h' : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) = 1 := eq_of_sub_eq_zero h
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact exclusion_of_tower hf hg hcA hcB (by norm_num) hRdeg le_rfl le_rfl (by norm_num)
    (by norm_num) hlone hT hmax hG hGmem (hAcol_widths hGA) hBcol hp₂G
    hcutq hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hf hg
      (ρ := (g.natDegree : 𝕜) / (f.natDegree : 𝕜))
      (κ := ((E₀ : 𝕜) - 3 * ((g.natDegree : 𝕜) - 1 + k * f.natDegree)) / (f.natDegree : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ hp₂G hp₂r

/-! ### §3.1 with the weighted cut, assembled

Same shape as `no_relation_three`, but the row count is the group's own and the cut is asked for
only where the spacing puts it: at the top-row monomial of largest `a`. -/
theorem no_relation_three_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v P Q : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (f.natDegree : ℤ) * P = (g.natDegree : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨gc, ⟨pS, hpS, hgpS⟩, hRdeg, hRne, hT0⟩ :=
    cond3_of_class_overflow_fam cA cB hA₀ hB₀ Sset hbox hr3 hu hv hcard
  have hdomne : (Sset.filter (fun q => gc q ≠ 0)).Nonempty :=
    ⟨pS, Finset.mem_filter.2 ⟨hpS, hgpS⟩⟩
  obtain ⟨cs, hcsmem, hcsmax⟩ := Finset.exists_max_image (Sset.filter (fun q => gc q ≠ 0))
    (fun q => expo k ℓ f.natDegree g.natDegree 3 q) hdomne
  obtain ⟨hcsS, hcsg⟩ := Finset.mem_filter.1 hcsmem
  exact exclusion_wt hf hg hcA hcB hAg hBg hlone hAk hPQ hPQρ Sset hbox hr3 hu hv hmn
    (dom := fun c => gc c ≠ 0) hRdeg hRne hT0
    (fun a b r hne => supp_shift_famOf hne)
    ⟨cs, hcsS, coeff_shift_famOf_max hf hg _ _ hbox hcsS hcsg
      (fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)),
     fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)⟩
    hwt

/-! ### The weighted cut, cleared of denominators

The uniform route pays `3 (s₀ - 1)` on every monomial of the cut region.  Here the `α`-surplus
pays instead: on a monomial whose `a` is at least `2 P s`, the factor `α = 1 + 3/(2P)` already
carries `3 s` more than `a` itself, and `m · 3 s` is exactly the room the tower of height `s`
needs over the row `r`. -/
theorem hwt_of_cutMons {k ℓ m n Na Nb P : ℕ} {α ρ : ℝ} {T : Fin 4 → ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hP : 0 < P) (hαdef : α = 1 + 3 / (2 * (P : ℝ)))
    (hρdef : ρ = (n : ℝ) / m)
    (hTle : ∀ r : Fin 4, T r ≤ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ) :
    ∀ pt ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * P * s ≤ pt.1 → ∀ i j : ℕ, j ≤ pt.2.2 →
      i + j ≤ pt.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
  intro pt hpt s hs i j hj hij
  obtain ⟨r, hrval, hcut⟩ := mem_cutMons_cut hpt
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  -- the tower's exponent is at most `3 s m + 3 r n`
  obtain ⟨d, hd⟩ : ∃ d, pt.2.2 = j + d := ⟨pt.2.2 - j, by omega⟩
  have hid : i ≤ d + s := by omega
  have hexp : i * 3 * m + j * 3 * n ≤ s * 3 * m + pt.2.2 * 3 * n := by
    have h1 : i * (3 * m) ≤ (d + s) * (3 * m) := Nat.mul_le_mul_right _ hid
    have h2 : (d + s) * (3 * m) = d * (3 * m) + s * (3 * m) := by ring
    have h3 : d * (3 * m) ≤ d * (3 * n) := Nat.mul_le_mul_left _ (by omega)
    have h4 : d * (3 * n) + j * (3 * n) = pt.2.2 * (3 * n) := by rw [hd]; ring
    have e1 : i * 3 * m = i * (3 * m) := by ring
    have e2 : j * 3 * n = j * (3 * n) := by ring
    have e3 : s * 3 * m = s * (3 * m) := by ring
    have e4 : pt.2.2 * 3 * n = pt.2.2 * (3 * n) := by ring
    omega
  -- the cut at `pt`
  have hcut' : α * pt.1 + ρ * pt.2.1
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ := by
    have := hTle r
    rw [hrval] at this
    linarith
  -- the `α`-surplus at `pt`
  have hsR : (2 * (P : ℝ) * s) ≤ (pt.1 : ℝ) := by
    have : ((2 * P * s : ℕ) : ℝ) ≤ ((pt.1 : ℕ) : ℝ) := by exact_mod_cast hs
    push_cast at this; linarith
  have hαa : (pt.1 : ℝ) + 3 * s ≤ α * pt.1 := by
    have hc : (0 : ℝ) < 3 / (2 * (P : ℝ)) := by positivity
    have h1 : (3 / (2 * (P : ℝ))) * (2 * (P : ℝ) * s) ≤ (3 / (2 * (P : ℝ))) * pt.1 :=
      mul_le_mul_of_nonneg_left hsR hc.le
    have h2 : (3 / (2 * (P : ℝ))) * (2 * (P : ℝ) * s) = 3 * s := by
      field_simp
    rw [hαdef]
    nlinarith [h1, h2]
  have hmρ : (m : ℝ) * ρ = n := by rw [hρdef]; field_simp
  have hkey : (m : ℝ) * pt.1 + (n : ℝ) * pt.2.1 + 3 * (s : ℝ) * m + 3 * (pt.2.2 : ℝ) * n
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by
    have h := mul_lt_mul_of_pos_left hcut' hmR
    have e1 : (m : ℝ) * (((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ)
        = ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) - 3 * (pt.2.2 : ℝ) * ((m : ℝ) * ρ) := by
      field_simp
    rw [e1, hmρ] at h
    nlinarith [mul_le_mul_of_nonneg_left hαa hmR.le, hmρ]
  -- cast back to `ℤ`
  have hZ : ((m * pt.1 + n * pt.2.1 + s * 3 * m + pt.2.2 * 3 * n : ℕ) : ℤ)
      < DmR k ℓ m n pt.2.2 := by
    have : ((m * pt.1 + n * pt.2.1 + s * 3 * m + pt.2.2 * 3 * n : ℕ) : ℝ)
        < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hpteta : pt = (pt.1, pt.2.1, pt.2.2) := rfl
  rw [hpteta, slack_three]
  have hexpZ : ((i * 3 * m + j * 3 * n : ℕ) : ℤ) ≤ ((s * 3 * m + pt.2.2 * 3 * n : ℕ) : ℤ) := by
    exact_mod_cast hexp
  push_cast at hZ hexpZ ⊢
  linarith

/-! ### The two assembly steps, with the weighted cut in place of `hslice` and `hcut` -/

/-- `excluded_of_cut_count` with the weighted cut. -/
theorem excluded_of_cut_count_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb P Q : ℕ} (hNa : 0 < Na) (hNb : 0 < Nb) (hAk : Na ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (f.natDegree : ℤ) * P = (g.natDegree : ℤ) * Q)
    (hgt : k * ℓ < (cutMons α ρ T Na Nb).card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hwt : ∀ p ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 →
      i + j ≤ p.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨u, hu2, v, hv2, hcard⟩ := exists_overflow_class (k' := k) (ℓ' := ℓ) hgt
  have hu' : u % 2 = u := Nat.mod_eq_of_lt (Finset.mem_range.1 hu2)
  have hv' : v % 2 = v := Nat.mod_eq_of_lt (Finset.mem_range.1 hv2)
  refine no_relation_three_wt hf hg hcA hcB hAg hBg hlone hNa hNb hAk hPQ hPQρ
    ((cutMons α ρ T Na Nb).filter fun p => clsX k p = u ∧ clsY ℓ p = v)
    ?_ ?_ ?_ ?_ hcard hmn ?_
  · intro p hp
    have h := mem_cutMons (Finset.mem_filter.1 hp).1
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    exact (mem_cutMons (Finset.mem_filter.1 hp).1).2.2
  · intro p hp
    rw [hu']
    exact (Finset.mem_filter.1 hp).2.1
  · intro p hp
    rw [hv']
    exact (Finset.mem_filter.1 hp).2.2
  · intro p hp
    exact hwt p (Finset.mem_filter.1 hp).1

/-- `excluded_of_108` with the weighted cut. -/
theorem excluded_of_108_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hcop : Nat.Coprime pn qn)
    (hPQρ : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hmn : f.natDegree ≠ g.natDegree)
    (hwt : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * pn * s ≤ pt.1 → ∀ i j : ℕ, j ≤ pt.2.2 →
      i + j ≤ pt.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 pt) :
    False := by
  have hppos : 0 < pn := by omega
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  exact excluded_of_cut_count_wt hf hg hcA hcB hAg hBg hlone hNa0 hNb0 hAk hcop hPQρ
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb)
    hmn hwt


/-! ### §3.1 for every `p ≥ 2`

The manuscript's (1) with `A = k - 1`, `B = ℓ - 1`, and no lower bound on `p`.  The count is the
one `excluded_of_cond1_narrow` already clears -- same `α = 1 + 3/(2p)`, same `T`, same box
`k × ℓ` -- and the cut is now paid by the spacing of the parity class instead of by a uniform
shrink, so the restriction `k ≤ p` of the narrow branch and the bound `p ≥ 16` of the shrunk one
both go away. -/
/- Downstream should cite **this** statement for §3.1.  `DThm31.excluded_of_cond1_narrow`,
`DThm31.excluded_of_cond1` and `DThm31.excluded_of_cond1_p16` are all strictly weaker than it --
`narrow` adds `k ≤ pn`, `excluded_of_cond1` adds the count conditions `hSpos`/`hbig`, and `p16`
adds `16 ≤ pn` -- so they are kept only as the record of how the bound came down, and nothing new
should depend on them, lest a reader conclude that §3.1 needs `p ≥ 16`. -/
theorem excluded_of_cond1_all [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    -- the manuscript's (1), with `A = k - 1` and `B = ℓ - 1`
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  -- `ρ > 1`
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  -- hypothesis (1), in `ℝ`
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  -- the cut data
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU
  -- `hNa` with `Na = k` : `T r / α ≤ T r ≤ k`
  have hNa : ∀ r, ⌈T r / α⌉₊ ≤ k := by
    intro r
    refine Nat.ceil_le.2 ?_
    rcases le_or_gt (T r) 0 with h | h
    · have : T r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hαpos.le
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc T r / α ≤ 0 := by assumption
        _ ≤ (k : ℝ) := this
    · have hle : T r / α ≤ T r := by
        rw [div_le_iff₀ hαpos]; nlinarith [h, hα1]
      exact le_trans hle (hTb r).1
  -- `hNb` with `Nb = ℓ` : `T r / ρ ≤ ℓ`
  have hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ ℓ := by
    intro r
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hρpos]
    have := (hTb r).2
    rw [hTdef]
    simpa [mul_comm] using this
  -- `hkρ`
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]
  -- `hT`
  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  refine excluded_of_108_wt (Na := k) (Nb := ℓ) hf hg hcA hcB hAg hBg hlone
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    hcop hrho (by omega) ?_
  exact hwt_of_cutMons (by omega) (le_of_lt hmn) hppos hαdef hρmn (fun r => le_rfl)




end JSP773.DPar
