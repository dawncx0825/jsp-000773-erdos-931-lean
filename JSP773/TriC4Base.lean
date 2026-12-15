import JSP773.TriC1
import JSP773.TriC4Chk

/-!
# Appendix C (k = ℓ = 3): the full `marks` replay (task T15), soundness layer

Two things live here.

* **The gluing lemmas.**  Both halves of the replay are split into many `decide +kernel`
  declarations along a natural index — the expansion table along its `B_k`, the block check along
  `JSP773.TriC1.blockList` — because the kernel's whnf cache is never reclaimed inside one
  declaration (measured elsewhere in this project: the same work takes 10 min 24 s as one
  declaration and 1 min 05 s split into ten).  The slices are stated as
  `(L.drop lo).take n = …` resp. `(((bs.drop lo).take n).all f) = true` and are chained back into a
  statement about the whole list by `tab_step` / `tab_done` resp. `all_step` / `all_done`, as the
  Cloud ruling of 2026-12-14 requires (chunks must be joined by a lemma, not left lying around).
  Nothing in them inspects an entry, so they cost no kernel time.
* **`marksA_sound`.**  `marksOKA c two Ltab capT (blockList c) = true`, together with the table
  identity and `certWF c = true`, gives the specification of plan_C §1.4 step 4,
  `specCoef c centF centG X Y p q D₁ D₂ = 0`, for **every** level pair, every `X, Y ≥ 1` and every
  label pair in range — with no membership side condition for the consumer to discharge
  (`p * X + q * Y + ΣD₁ + ΣD₂ < w` with `p, q ≥ 1` already forces `X + Y < w`).

`certWF c = true` is a genuine soundness premise, not a decoration: the key packing
`grp * 1024 + u₂ * 32 + v₂` and the base-`β` label code collide without it and a block can pass
vacuously (`JSP773.TriC1Def.certWF`).  It is proved by `decide +kernel` for each certificate.
-/

namespace JSP773.TriC4

open JSP773.TriC0 JSP773.TriC1

/-! ## The expansion table is a `List.map` -/

/-- `expandAll` is the map of the per-`B_k` expansion; everything below is a `List.map` lemma. -/
theorem expandAll_eq_map (two : Bool) (shF shG : List Nat) (cap : Nat) (js : List Jet) :
    expandAll two shF shG cap js
      = js.map (fun j => normEnts (expandPoly two shF shG cap j.u j.v j.ms)) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [expandAll, ih, List.map_cons]

theorem expandAll_append (two : Bool) (shF shG : List Nat) (cap : Nat) (l₁ l₂ : List Jet) :
    expandAll two shF shG cap (l₁ ++ l₂)
      = expandAll two shF shG cap l₁ ++ expandAll two shF shG cap l₂ := by
  rw [expandAll_eq_map, expandAll_eq_map, expandAll_eq_map, List.map_append]

theorem expandAll_length (two : Bool) (shF shG : List Nat) (cap : Nat) (js : List Jet) :
    (expandAll two shF shG cap js).length = js.length := by
  rw [expandAll_eq_map, List.length_map]

/-! ## Gluing the slices of the expansion table -/

/-- One step of the chain: a verified prefix of length `a` plus the next slice of length `b` make a
verified prefix of length `N = a + b`. -/
theorem tab_step {two : Bool} {shF shG : List Nat} {cap : Nat} {Ltab : List (List Ent)}
    {js : List Jet} {a b N : Nat} (hN : a + b = N)
    (h₁ : Ltab.take a = expandAll two shF shG cap (js.take a))
    (h₂ : (Ltab.drop a).take b = expandAll two shF shG cap ((js.drop a).take b)) :
    Ltab.take N = expandAll two shF shG cap (js.take N) := by
  subst hN
  rw [List.take_add, List.take_add, expandAll_append, h₁, h₂]

/-- The end of the chain: a verified prefix at least as long as both lists is the whole identity. -/
theorem tab_done {two : Bool} {shF shG : List Nat} {cap : Nat} {Ltab : List (List Ent)}
    {js : List Jet} {N : Nat}
    (h : Ltab.take N = expandAll two shF shG cap (js.take N))
    (hL : Ltab.length ≤ N) (hj : js.length ≤ N) :
    Ltab = expandAll two shF shG cap js := by
  rwa [List.take_of_length_le hL, List.take_of_length_le hj] at h

/-! ## Gluing the slices of a `List.all` -/

theorem all_step {α : Type*} {f : α → Bool} {l : List α} {a b N : Nat} (hN : a + b = N)
    (h₁ : (l.take a).all f = true) (h₂ : ((l.drop a).take b).all f = true) :
    (l.take N).all f = true := by
  subst hN
  rw [List.take_add, List.all_append, h₁, h₂, Bool.and_self]

theorem all_done {α : Type*} {f : α → Bool} {l : List α} {N : Nat}
    (h : (l.take N).all f = true) (hl : l.length ≤ N) : l.all f = true := by
  rwa [List.take_of_length_le hl] at h

/-! ### Toy instances of the two chains

These exercise exactly the shape the generator emits, so that a change in the `List` API is caught
here rather than in a module that takes an hour to compile. -/

private example : ([1, 2, 3, 4, 5] : List Nat).all (fun n => decide (n < 10)) = true := by
  have s0 : (([1, 2, 3, 4, 5] : List Nat).take 1).all (fun n => decide (n < 10)) = true := by
    decide
  have s1 : ((([1, 2, 3, 4, 5] : List Nat).drop 1).take 2).all (fun n => decide (n < 10))
      = true := by decide
  have s2 : ((([1, 2, 3, 4, 5] : List Nat).drop 3).take 2).all (fun n => decide (n < 10))
      = true := by decide
  have h1 := all_step (N := 3) rfl s0 s1
  have h2 := all_step (N := 5) rfl h1 s2
  exact all_done h2 (by decide)

private example : ([[], []] : List (List Ent))
    = expandAll true [1] [2] 3 [⟨1, 1, []⟩, ⟨2, 2, []⟩] := by
  have s0 : ([[], []] : List (List Ent)).take 1
      = expandAll true [1] [2] 3 ([(⟨1, 1, []⟩ : Jet), ⟨2, 2, []⟩].take 1) := by decide
  have s1 : (([[], []] : List (List Ent)).drop 1).take 1
      = expandAll true [1] [2] 3 (([(⟨1, 1, []⟩ : Jet), ⟨2, 2, []⟩].drop 1).take 1) := by decide
  exact tab_done (tab_step (N := 2) rfl s0 s1) (by decide) (by decide)

/-! ## Membership in `blockList` -/

/-- Every `(r, h, X, Y)` with `X, Y ≥ 1` and `X + Y < w` is a block.  (`JSP773.TriC1.blocksOf_spec`
is the converse.) -/
theorem mem_blockList {c : Cert} {centF centG : Bool} {X Y : Nat}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X + Y < c.w) : (centF, centG, X, Y) ∈ blockList c := by
  have hx : X - 1 + 1 = X := by omega
  have hy : Y - 1 + 1 = Y := by omega
  rw [blockList, List.mem_flatMap]
  refine ⟨centF, by cases centF <;> simp, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨centG, by cases centG <;> simp, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨X - 1, List.mem_range.2 (by omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨Y - 1, List.mem_range.2 (by omega), ?_⟩
  rw [hx, hy, if_pos hXY]

/-! ## The replay is sound -/

/-- **The whole `marks` certificate, as the maths layer needs it.**  Given

* `certWF c = true` (a soundness premise, see above),
* `Ltab` the expansion table at truncation `capT < c.w`,
* and `marksOKA c two Ltab capT (blockList c) = true` — the `decide +kernel` replay,

every coefficient of plan_C §1.4 step 4 vanishes: for every level pair `(r, h)`, every `X, Y ≥ 1`,
every multiplicity pair `p, q ≥ 1` and every label pair `(D₁, D₂)` of total weight below the
truncation, `specCoef c centF centG X Y p q D₁ D₂ = 0`.  With plan_C §1.4 steps 1–3 and the order
filtration of plan_C §2.2 this is `OrdGE τ 0 (Jval c f g)` at a common marked point, i.e. theorem
(M).  For the one-sided route (`two = false`) only the instances with `D₁ = []` are claimed. -/
theorem marksA_sound {c : Cert} {two : Bool} {Ltab : List (List Ent)} {capT : Nat}
    (hWF : certWF c = true)
    (hL : Ltab = expandAll two c.shF c.shG capT c.jets) (hcapT : capT < c.w)
    (hA : marksOKA c two Ltab capT (blockList c) = true)
    (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hone : two = false → D₁ = [])
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  have hXY : X + Y < c.w := by omega
  have hb : blockOKA1 c two Ltab capT centF centG X Y = true :=
    (List.all_eq_true.1 hA) _ (mem_blockList hX hY hXY)
  rw [blockOKA1] at hb
  by_cases hcap : capOf c X Y ≤ capT
  · rw [if_pos hcap] at hb
    exact block_sound c two Ltab capT centF centG X Y p q D₁ D₂ hWF hL hcapT hcap hX hY hp hq
      hone hb htr
  · rw [if_neg hcap] at hb
    exact block_sound c two _ (capOf c X Y) centF centG X Y p q D₁ D₂ hWF rfl
      (by rw [capOf]; omega) (le_refl _) hX hY hp hq hone hb htr

end JSP773.TriC4
