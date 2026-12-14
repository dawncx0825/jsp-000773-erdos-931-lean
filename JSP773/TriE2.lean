import JSP773.TriE1
import JSP773.TriC9Grid

/-!
# The general-format exclusion theorems (the order/exclusion half, step 3)

The general-format analogues of `JSP773.TriC2.exclusion_onePole` / `exclusion_twoPole` and of their
`(I, J)`-general versions `JSP773.TriD.exclusion_onePole_gen` / `exclusion_twoPole_gen`, now over
`JSP773.TriD.JvalG` and `JSP773.TriD.SlackG`:

* `exclusion_onePoleG` — polynomial coordinates with poles of orders `m`, `n` at infinity and
  marked points matching away from one point `δ`;
* `exclusion_twoPoleG` — Laurent coordinates with poles at both `0` and `∞` and marked points
  matching on `𝕜 ∖ {0}`.

As in `JSP773/TriD2.lean` the implicit `m < n` of the two-level originals becomes an explicit
positivity hypothesis, and the strictness is read off `JSP773.RF.eq_zero_of_orders` /
`eq_zero_of_orders_two`: `0 ≤ m·I + n·J` for one pole, `0 < m·I + n·J` for two.  Neither theorem
uses `JSP773.TriC2.certOK` — whose `1 ≤ c.s` the general data violates for even `k` — only
`JSP773.TriD.certWFG` and `sideOK`.

## The marked points

The hypotheses are stated with `JSP773.TriE.IsMarkS S f τ`, i.e. `0 < ord_τ ∏_i (f − v_i)` for the
level list of the side.  `denG_gridSideOf` identifies that product with `JSP773.TriC9.gridNum k 2
(k+1)`, so `isMarkS_gridSideOf` turns it into `JSP773.TriC9.IsMarkG k 2 (k+1)` — whose marked
points are, by `JSP773.TriC9.isMarkG_coordP` / `isMarkG_coordL`, the zeros of
`∏_{i=1}^{k}(F + i)` resp. `∏_{i=1}^{k}(F + i t^m)`, i.e. the `matching` field of
`OnePoleData k ℓ` / `TwoPoleData k ℓ` verbatim.  `exclusion_onePoleG_grid` and
`exclusion_twoPoleG_grid` are the two theorems with that translation already applied; they are the
form the five length pairs `(4,3), (5,3), (5,4), (6,3), (7,3)` consume.  `isMarkS_triSide` is the
degeneration check: at Appendix C's own side `IsMarkS` is `JSP773.TriC2.IsMarkC`.

`JSP773/TriC9Grid.lean` is imported and **not** edited.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriE

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC9 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## The exclusion theorems -/

section Excl

variable [IsAlgClosed 𝕜]

/-- **Theorem X for the general format, one pole.**  Polynomial coordinates `f`, `g` with poles of
orders `m`, `n` at infinity and marked points matching away from one point `δ`: with the
certificate's marked-point regularity, the slack inequality, `0 ≤ m·I + n·J` and `J ≠ 0`, there is
no such configuration. -/
theorem exclusion_onePoleG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 ≤ (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMarkS S f τ ↔ IsMarkS T g τ))
    (hmark : ∀ τ : 𝕜, IsMarkS S f τ → IsMarkS T g τ → RF.OrdGE τ 0 (JvalG S T c f g))
    (hJne : JvalG S T c f g ≠ 0) : False := by
  obtain ⟨hw1, -, -, -⟩ := certWFG_spec hwf
  have hfne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hm hfinf l.1
  have hgne : ∀ l ∈ levVR T, g - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hn hginf l.1
  have hwz : ((c.w - 1 : ℕ) : ℤ) = (c.w : ℤ) - 1 := by
    push_cast [Nat.cast_sub hw1]
    ring
  have hef : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ellG S f) := fun τ => ordGE_ellG_neg_one hfne
  have heg : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ellG T g) := fun τ => ordGE_ellG_neg_one hgne
  -- away from `δ`: both marked (certificate) or neither (regularity)
  have hfin : ∀ τ : 𝕜, τ ≠ δ → RF.OrdGE τ 0 (JvalG S T c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkS S f τ
    · exact hmark τ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkS T g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_JvalG_regular c S T (hfreg τ) (hgreg τ)
        (ordGE_ellG_of_not_mark (hfreg τ) hfne hmk)
        (ordGE_ellG_of_not_mark (hgreg τ) hgne hmg)
  -- at `δ`: a pole of order at most `w - 1`
  have hδ : RF.OrdGE δ (-((c.w - 1 : ℕ) : ℤ)) (JvalG S T c f g) := by
    have hbound : RF.OrdGE δ (1 - (c.w : ℤ)) (JvalG S T c f g) := by
      by_cases hmk : IsMarkS S f δ
      · exact ordGE_JvalG_lone c S T hwf (hfreg δ) (hgreg δ) (hef δ) (heg δ)
          (Or.inl (ordGE_preG_of_mark hS (hfreg δ) hfne hmk))
      · by_cases hmg : IsMarkS T g δ
        · exact ordGE_JvalG_lone c S T hwf (hfreg δ) (hgreg δ) (hef δ) (heg δ)
            (Or.inr (ordGE_preG_of_mark hT (hgreg δ) hgne hmg))
        · exact (ordGE_JvalG_regular c S T (hfreg δ) (hgreg δ)
            (ordGE_ellG_of_not_mark (hfreg δ) hfne hmk)
            (ordGE_ellG_of_not_mark (hgreg δ) hgne hmg)).mono (by omega)
    exact hbound.mono (by omega)
  -- at infinity: vanishing to order `> w - 1`
  have hinf : RF.InfGE (((c.w - 1 : ℕ) : ℤ) + 1) (JvalG S T c f g) := by
    refine (infGE_JvalG c S T I J hS hT hwf hm hn hfinf hginf hslack).mono ?_
    omega
  exact hJne (RF.eq_zero_of_orders _ δ (c.w - 1) hfin hδ hinf)

/-- **Theorem X for the general format, two poles.**  Laurent coordinates with poles of orders `m`,
`n` at both `0` and `∞` and marked points matching on `𝕜 ∖ {0}`.  Here
`JSP773.RF.eq_zero_of_orders_two` needs one and the same `W` on both sides, which forces the
*strict* positivity `0 < m·I + n·J`. -/
theorem exclusion_twoPoleG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 < (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackG c S T I J m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkS S f τ ↔ IsMarkS T g τ))
    (hmark : ∀ τ : 𝕜, τ ≠ 0 → IsMarkS S f τ → IsMarkS T g τ → RF.OrdGE τ 0 (JvalG S T c f g))
    (hJne : JvalG S T c f g ≠ 0) : False := by
  have hfne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hm hfinf l.1
  have hgne : ∀ l ∈ levVR T, g - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hn hginf l.1
  have hfin : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 (JvalG S T c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkS S f τ
    · exact hmark τ hτ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkS T g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_JvalG_regular c S T (hfreg τ hτ) (hgreg τ hτ)
        (ordGE_ellG_of_not_mark (hfreg τ hτ) hfne hmk)
        (ordGE_ellG_of_not_mark (hgreg τ hτ) hgne hmg)
  have hzero : RF.OrdGE 0 (-((c.w : ℤ) - ((m : ℤ) * I + (n : ℤ) * J))) (JvalG S T c f g) :=
    (ordGE_JvalG_pole c S T I J hS hT hwf hm hn hf0 hg0 hslack).mono (by omega)
  have hinf : RF.InfGE (((c.w : ℤ) - ((m : ℤ) * I + (n : ℤ) * J)) + 1) (JvalG S T c f g) := by
    refine (infGE_JvalG c S T I J hS hT hwf hm hn hfinf hginf hslack).mono ?_
    omega
  exact hJne (RF.eq_zero_of_orders_two _ ((c.w : ℤ) - ((m : ℤ) * I + (n : ℤ) * J))
    hfin hzero hinf)

end Excl

/-! ## The marked points of the two side instances -/

private lemma prod_list_range {M : Type*} [CommMonoid M] (F : ℕ → M) : ∀ k : ℕ,
    ((List.range k).map F).prod = ∏ i ∈ Finset.range k, F i
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_list_range F k,
      Finset.prod_range_succ]
    simp

/-- **Degeneration.**  The common denominator of Appendix C's own side is `f (f² − 1)`. -/
lemma denG_triSide (s A : ℕ) (f : RatFunc 𝕜) : denG (triSide s A) f = f * (f ^ 2 - 1) := by
  rw [denG, triSide, levVR]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  ring

/-- **Degeneration.**  At Appendix C's own side `IsMarkS` is `JSP773.TriC2.IsMarkC`. -/
lemma isMarkS_triSide (s A : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (triSide s A) f τ ↔ IsMarkC f τ := by
  rw [IsMarkS, IsMarkC, denG_triSide]

/-- **The bridge to `JSP773.TriC9.gridNum`**: the common denominator of the manuscript's own side
at length `k` is the marked-value product of the `k`-point grid read in the coordinate
`f = 2F + (k+1)`.  (The level list runs through the grid in the opposite order, which is why the
proof reflects the range.) -/
lemma denG_gridSideOf (sB aB k : ℕ) (f : RatFunc 𝕜) :
    denG (gridSideOf sB aB k) f = gridNum k 2 ((k : ℤ) + 1) f := by
  have hmap : (levVR (gridSideOf sB aB k)).map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))
      = (List.range k).map (fun i => f - ((gridV k i : Int) : RatFunc 𝕜)) := by
    rw [levVR, gridSideOf]
    simp [List.map_map, Function.comp]
  have hIcc : (Finset.Icc 1 k) = Finset.Ico 1 (k + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [denG, hmap, prod_list_range, gridNum, hIcc, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  refine (Finset.prod_range_reflect (fun j => f - ((gridV k j : Int) : RatFunc 𝕜)) k).symm.trans ?_
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
  rw [gridV, h1]
  push_cast
  ring

/-- **The bridge to `JSP773.TriC9.IsMarkG`**: the marked points of the manuscript's own side are
the marked points of the `k`-point grid in the coordinate `f = 2F + (k+1)`, which
`JSP773.TriC9.isMarkG_coordP` / `isMarkG_coordL` identify with the `matching` field of
`OnePoleData k ℓ` / `TwoPoleData k ℓ`. -/
lemma isMarkS_gridSideOf (sB aB k : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (gridSideOf sB aB k) f τ ↔ IsMarkG k 2 ((k : ℤ) + 1) f τ := by
  rw [IsMarkS, IsMarkG, denG_gridSideOf]

lemma isMarkS_gridSideF (c : Cert) (k : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (gridSideF c k) f τ ↔ IsMarkG k 2 ((k : ℤ) + 1) f τ :=
  isMarkS_gridSideOf c.s c.A k f τ

lemma isMarkS_gridSideG (c : Cert) (l : ℕ) (g : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (gridSideG c l) g τ ↔ IsMarkG l 2 ((l : ℤ) + 1) g τ :=
  isMarkS_gridSideOf c.t0 c.B l g τ

/-! ## The two exclusion theorems in the form the length pairs consume -/

section Grid

variable [IsAlgClosed 𝕜]

/-- **`exclusion_onePoleG` with the marked points read off the grid**: the hypotheses `hmatch` and
`hmark` are stated with `JSP773.TriC9.IsMarkG k 2 (k+1)`, whose marked points are the zeros of
`∏_{i=1}^{k}(F + i)` — the `matching` field of `OnePoleData k ℓ`. -/
theorem exclusion_onePoleG_grid (c : Cert) (k l : ℕ) (I J : ℤ)
    (hS : sideOK (gridSideF c k) = true) (hT : sideOK (gridSideG c l) = true)
    (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 ≤ (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c (gridSideF c k) (gridSideG c l) I J m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ →
      (IsMarkG k 2 ((k : ℤ) + 1) f τ ↔ IsMarkG l 2 ((l : ℤ) + 1) g τ))
    (hmark : ∀ τ : 𝕜, IsMarkG k 2 ((k : ℤ) + 1) f τ → IsMarkG l 2 ((l : ℤ) + 1) g τ →
      RF.OrdGE τ 0 (JvalG (gridSideF c k) (gridSideG c l) c f g))
    (hJne : JvalG (gridSideF c k) (gridSideG c l) c f g ≠ 0) : False :=
  exclusion_onePoleG c (gridSideF c k) (gridSideG c l) I J hS hT hwf hm hn hpos hfreg hgreg
    hfinf hginf hslack
    (fun τ hτ => by
      rw [isMarkS_gridSideF, isMarkS_gridSideG]
      exact hmatch τ hτ)
    (fun τ h1 h2 => hmark τ ((isMarkS_gridSideF c k f τ).1 h1)
      ((isMarkS_gridSideG c l g τ).1 h2))
    hJne

/-- **`exclusion_twoPoleG` with the marked points read off the grid**: `hmatch` and `hmark` are
stated with `JSP773.TriC9.IsMarkG k 2 (k+1)`, whose marked points away from `0` are the zeros of
`∏_{i=1}^{k}(F + i t^m)` — the `matching` field of `TwoPoleData k ℓ`. -/
theorem exclusion_twoPoleG_grid (c : Cert) (k l : ℕ) (I J : ℤ)
    (hS : sideOK (gridSideF c k) = true) (hT : sideOK (gridSideG c l) = true)
    (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 < (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackG c (gridSideF c k) (gridSideG c l) I J m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      (IsMarkG k 2 ((k : ℤ) + 1) f τ ↔ IsMarkG l 2 ((l : ℤ) + 1) g τ))
    (hmark : ∀ τ : 𝕜, τ ≠ 0 → IsMarkG k 2 ((k : ℤ) + 1) f τ → IsMarkG l 2 ((l : ℤ) + 1) g τ →
      RF.OrdGE τ 0 (JvalG (gridSideF c k) (gridSideG c l) c f g))
    (hJne : JvalG (gridSideF c k) (gridSideG c l) c f g ≠ 0) : False :=
  exclusion_twoPoleG c (gridSideF c k) (gridSideG c l) I J hS hT hwf hm hn hpos hfreg hgreg
    hfinf hginf hf0 hg0 hslack
    (fun τ hτ => by
      rw [isMarkS_gridSideF, isMarkS_gridSideG]
      exact hmatch τ hτ)
    (fun τ hτ h1 h2 => hmark τ hτ ((isMarkS_gridSideF c k f τ).1 h1)
      ((isMarkS_gridSideG c l g τ).1 h2))
    hJne

end Grid

#print axioms exclusion_onePoleG
#print axioms exclusion_twoPoleG
#print axioms denG_gridSideOf
#print axioms isMarkS_gridSideOf
#print axioms isMarkS_triSide
#print axioms exclusion_onePoleG_grid
#print axioms exclusion_twoPoleG_grid

end JSP773.TriE

end
