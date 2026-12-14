import Mathlib
import JSP773.TriC1Def

/-!
# Appendix C: the soundness bridge, algebraic base layer (task T8, part 1)

`denK ψ L` is the value of an entry list under a weight that depends **only on the sort key**.
Every rearrangement the checker of `JSP773.TriC0` performs — `mergeAdd`, the balanced merge tree
`mergeAll`, `normEnts`, `scaleEnts` — is invisible to `denK`, which is what makes the bridge to
the specification `specCoef` possible.  `coefK k` is the instance picking out one key.

Also here: the elementary facts about `subCoef` and the injectivity of the base-`β` label code.
-/

namespace JSP773.TriC1

open JSP773.TriC0

/-! ## The key-indexed denotation -/

/-- The value of an entry list under a weight depending only on the sort key. -/
def denK (ψ : Nat → Int) : List Ent → Int
  | [] => 0
  | e :: es => ψ e.key * ((e.p : Int) - e.n) + denK ψ es

@[simp] lemma denK_nil (ψ : Nat → Int) : denK ψ [] = 0 := rfl

@[simp] lemma denK_cons (ψ : Nat → Int) (e : Ent) (es : List Ent) :
    denK ψ (e :: es) = ψ e.key * ((e.p : Int) - e.n) + denK ψ es := rfl

lemma denK_append (ψ : Nat → Int) : ∀ A B : List Ent,
    denK ψ (A ++ B) = denK ψ A + denK ψ B
  | [], B => by simp
  | a :: A, B => by simp [denK_append ψ A B]; ring

/-- The coefficient sitting at one sort key. -/
def coefK (k : Nat) : List Ent → Int := denK (fun k' => if k' = k then 1 else 0)

@[simp] lemma coefK_nil (k : Nat) : coefK k [] = 0 := rfl

lemma coefK_cons (k : Nat) (e : Ent) (es : List Ent) :
    coefK k (e :: es) = (if e.key = k then ((e.p : Int) - e.n) else 0) + coefK k es := by
  simp only [coefK, denK_cons]
  split <;> simp

lemma coefK_append (k : Nat) (A B : List Ent) :
    coefK k (A ++ B) = coefK k A + coefK k B := denK_append _ A B

/-! ## `splitLt` and `mergeAdd` -/

lemma splitLt_append (k : Nat) : ∀ L : List Ent, (splitLt k L).1 ++ (splitLt k L).2 = L
  | [] => rfl
  | y :: ys => by
    simp only [splitLt]
    split
    · simpa using splitLt_append k ys
    · rfl

lemma denK_mergeAdd (ψ : Nat → Int) : ∀ A B : List Ent,
    denK ψ (mergeAdd A B) = denK ψ A + denK ψ B
  | [], B => by simp [mergeAdd]
  | x :: A, B => by
    have hB : denK ψ (splitLt x.key B).1 + denK ψ (splitLt x.key B).2 = denK ψ B := by
      rw [← denK_append, splitLt_append]
    rcases hr : (splitLt x.key B).2 with _ | ⟨y, ys⟩ <;> rw [hr] at hB
    · simp only [mergeAdd, hr, denK_append, denK_cons, denK_nil, add_zero] at hB ⊢
      rw [← hB]; ring
    · cases hk : y.key == x.key
      · have hk' : ¬ y.key = x.key := by simpa using hk
        simp only [mergeAdd, hr, hk, Bool.false_eq_true, if_false, denK_append, denK_cons,
          denK_mergeAdd ψ A (y :: ys), denK_nil] at hB ⊢
        rw [← hB]; ring
      · have hk' : y.key = x.key := by simpa using hk
        simp only [mergeAdd, hr, hk, if_true, denK_append, denK_cons,
          denK_mergeAdd ψ A ys, denK_nil] at hB ⊢
        rw [← hB, hk']; push_cast; ring

lemma coefK_mergeAdd (k : Nat) (A B : List Ent) :
    coefK k (mergeAdd A B) = coefK k A + coefK k B := denK_mergeAdd _ A B

/-! ## The balanced merge tree -/

lemma mergeRound_length : ∀ l : List (List Ent), (mergeRound l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [mergeRound]
  | _ :: _ :: rest => by
    simp only [mergeRound, List.length_cons, mergeRound_length rest]
    omega

lemma denK_mergeRound (ψ : Nat → Int) : ∀ l : List (List Ent),
    ((mergeRound l).map (denK ψ)).sum = (l.map (denK ψ)).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [mergeRound, List.map_cons, List.sum_cons, denK_mergeAdd,
      denK_mergeRound ψ rest]
    ring

lemma denK_mergeFuel (ψ : Nat → Int) : ∀ (f : Nat) (l : List (List Ent)), l.length ≤ f →
    denK ψ (mergeFuel f l) = (l.map (denK ψ)).sum
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [mergeFuel]
  | f + 1, [], _ => by simp [mergeFuel]
  | f + 1, [a], _ => by simp [mergeFuel]
  | f + 1, a :: b :: rest, h => by
    have hlen : (mergeRound (a :: b :: rest)).length ≤ f := by
      rw [mergeRound_length]
      simp only [List.length_cons] at h ⊢
      omega
    show denK ψ (mergeFuel f (mergeRound (a :: b :: rest))) = _
    rw [denK_mergeFuel ψ f _ hlen, denK_mergeRound]

lemma denK_mergeAll (ψ : Nat → Int) (l : List (List Ent)) :
    denK ψ (mergeAll l) = (l.map (denK ψ)).sum :=
  denK_mergeFuel ψ _ l (Nat.le_succ _)

/-! ## Sign flips, normalisation and scaling -/

lemma denK_negEnts (ψ : Nat → Int) : ∀ L : List Ent, denK ψ (negEnts L) = - denK ψ L
  | [] => by simp [negEnts]
  | e :: es => by
    simp only [negEnts, denK_cons, denK_negEnts ψ es]
    ring

lemma denK_epsEnts (ψ : Nat → Int) (i : Nat) (L : List Ent) :
    denK ψ (epsEnts i L) = (if i % 2 = 0 then (-1 : Int) else 1) * denK ψ L := by
  unfold epsEnts
  by_cases h : i % 2 == 0
  · have h' : i % 2 = 0 := by simpa using h
    simp [h, h', denK_negEnts]
  · have h' : ¬ i % 2 = 0 := by simpa using h
    simp [h, h']

lemma denK_normEnts (ψ : Nat → Int) : ∀ L : List Ent, denK ψ (normEnts L) = denK ψ L
  | [] => by simp [normEnts]
  | e :: es => by
    rw [normEnts]
    split
    · rename_i h1
      have h1' : e.p = e.n := by simpa using h1
      rw [denK_normEnts ψ es, denK_cons, h1']
      simp
    · split
      · rename_i h1 h2
        rw [denK_cons, denK_normEnts ψ es, denK_cons]
        have hc : ((e.p - e.n : Nat) : Int) = (e.p : Int) - e.n := by omega
        simp only [hc, Nat.cast_zero, sub_zero]
      · rename_i h1 h2
        rw [denK_cons, denK_normEnts ψ es, denK_cons]
        have hc : ((e.n - e.p : Nat) : Int) = (e.n : Int) - e.p := by omega
        simp only [hc, Nat.cast_zero, zero_sub]
        ring_nf

/-- An entry list is *normalised* when every entry carries its coefficient on one side; that is
what `normEnts` produces and what `scaleEnts` assumes. -/
def NormL (L : List Ent) : Prop := ∀ e ∈ L, e.p = 0 ∨ e.n = 0

lemma normEnts_norm : ∀ L : List Ent, NormL (normEnts L)
  | [] => by intro e he; simp [normEnts] at he
  | e :: es => by
    intro x hx
    rw [normEnts] at hx
    split at hx
    · exact normEnts_norm es x hx
    · split at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr rfl
        · exact normEnts_norm es x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl rfl
        · exact normEnts_norm es x hx

lemma denK_scaleEnts (ψ : Nat → Int) (sgn : Bool) (mag : Nat) : ∀ L : List Ent, NormL L →
    denK ψ (scaleEnts sgn mag L) = (if sgn then (-(mag : Int)) else (mag : Int)) * denK ψ L
  | [], _ => by simp [scaleEnts]
  | e :: es, hN => by
    have hNe : e.p = 0 ∨ e.n = 0 := hN e (by simp)
    have hNes : NormL es := fun x hx => hN x (by simp [hx])
    rw [scaleEnts, denK_cons, denK_scaleEnts ψ sgn mag es hNes, denK_cons]
    by_cases hn0 : e.n = 0
    · have hb : (e.n == 0) = true := by simpa using hn0
      cases sgn <;> simp [hb, hn0, Nat.cast_mul] <;> ring
    · have hb : ¬ (e.n == 0) = true := by simpa using hn0
      have hp : e.p = 0 := hNe.resolve_right hn0
      cases sgn <;> simp [hb, hp, Nat.cast_mul] <;> ring

/-! ## Shapes: the fields other than the coefficient -/

/-- Two entries agreeing on everything but the coefficient. -/
structure Shape (x e : Ent) : Prop where
  key : x.key = e.key
  grp : x.grp = e.grp
  sp : x.sp = e.sp
  u2 : x.u2 = e.u2
  v2 : x.v2 = e.v2

lemma Shape.rfl' (e : Ent) : Shape e e := ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma Shape.trans' {x y z : Ent} (h1 : Shape x y) (h2 : Shape y z) : Shape x z :=
  ⟨h1.key.trans h2.key, h1.grp.trans h2.grp, h1.sp.trans h2.sp, h1.u2.trans h2.u2,
    h1.v2.trans h2.v2⟩

/-- A predicate on entries that only looks at the key and the label data. -/
def ShapeInv (P : Ent → Prop) : Prop := ∀ x e, Shape x e → P e → P x

lemma mem_splitLt₁ (k : Nat) (L : List Ent) {x : Ent} (h : x ∈ (splitLt k L).1) : x ∈ L :=
  splitLt_append k L ▸ List.mem_append_left _ h

lemma mem_splitLt₂ (k : Nat) (L : List Ent) {x : Ent} (h : x ∈ (splitLt k L).2) : x ∈ L :=
  splitLt_append k L ▸ List.mem_append_right _ h

lemma mem_mergeAdd {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (A B : List Ent), (∀ e ∈ A, P e) → (∀ e ∈ B, P e) → ∀ x ∈ mergeAdd A B, P x
  | [], B, _, hB, x, hx => hB x (by simpa [mergeAdd] using hx)
  | a :: A, B, hA, hB, x, hx => by
    have hA' : ∀ e ∈ A, P e := fun e he => hA e (by simp [he])
    rw [mergeAdd] at hx
    rcases List.mem_append.1 hx with h | h
    · exact hB x (mem_splitLt₁ _ _ h)
    · rcases hr : (splitLt a.key B).2 with _ | ⟨y, ys⟩
      · simp only [hr] at h
        exact hA x h
      · have hmem : ∀ z ∈ y :: ys, z ∈ B := fun z hz =>
          mem_splitLt₂ a.key B (by rw [hr]; exact hz)
        have hys : ∀ e ∈ ys, P e := fun e he => hB e (hmem e (by simp [he]))
        simp only [hr] at h
        split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact hP _ a ⟨rfl, rfl, rfl, rfl, rfl⟩ (hA a (by simp))
          · exact mem_mergeAdd hP A ys hA' hys x h
        · rcases List.mem_cons.1 h with rfl | h
          · exact hA x (by simp)
          · exact mem_mergeAdd hP A (y :: ys) hA'
              (fun e he => hB e (hmem e he)) x h

lemma mem_negEnts {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (L : List Ent), (∀ e ∈ L, P e) → ∀ x ∈ negEnts L, P x
  | [], _, x, hx => by simp [negEnts] at hx
  | e :: es, hL, x, hx => by
    rw [negEnts] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hP _ e ⟨rfl, rfl, rfl, rfl, rfl⟩ (hL e (by simp))
    · exact mem_negEnts hP es (fun y hy => hL y (by simp [hy])) x hx

lemma mem_epsEnts {P : Ent → Prop} (hP : ShapeInv P) (i : Nat) (L : List Ent)
    (hL : ∀ e ∈ L, P e) : ∀ x ∈ epsEnts i L, P x := by
  unfold epsEnts
  split
  · exact mem_negEnts hP L hL
  · exact hL

lemma mem_normEnts {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (L : List Ent), (∀ e ∈ L, P e) → ∀ x ∈ normEnts L, P x
  | [], _, x, hx => by simp [normEnts] at hx
  | e :: es, hL, x, hx => by
    have hes : ∀ y ∈ es, P y := fun y hy => hL y (by simp [hy])
    rw [normEnts] at hx
    split at hx
    · exact mem_normEnts hP es hes x hx
    · split at hx <;>
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hP _ e ⟨rfl, rfl, rfl, rfl, rfl⟩ (hL e (by simp))
        · exact mem_normEnts hP es hes x hx

lemma mem_scaleEnts {P : Ent → Prop} (hP : ShapeInv P) (sgn : Bool) (mag : Nat) :
    ∀ (L : List Ent), (∀ e ∈ L, P e) → ∀ x ∈ scaleEnts sgn mag L, P x
  | [], _, x, hx => by simp [scaleEnts] at hx
  | e :: es, hL, x, hx => by
    rw [scaleEnts] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hP _ e ⟨rfl, rfl, rfl, rfl, rfl⟩ (hL e (by simp))
    · exact mem_scaleEnts hP sgn mag es (fun y hy => hL y (by simp [hy])) x hx

lemma mem_filterCap : ∀ (cap : Nat) (L : List Ent) {x}, x ∈ filterCap cap L → x ∈ L
  | _, [], x, hx => by simp [filterCap] at hx
  | cap, e :: es, x, hx => by
    rw [filterCap] at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_filterCap cap es hx)
    · exact List.mem_cons_of_mem _ (mem_filterCap cap es hx)

lemma mem_filterGrp : ∀ (g0 g1 : Nat) (L : List Ent) {x}, x ∈ filterGrp g0 g1 L → x ∈ L
  | _, _, [], x, hx => by simp [filterGrp] at hx
  | g0, g1, e :: es, x, hx => by
    rw [filterGrp] at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_filterGrp g0 g1 es hx)
    · exact List.mem_cons_of_mem _ (mem_filterGrp g0 g1 es hx)

lemma mem_mergeRound {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (l : List (List Ent)), (∀ L ∈ l, ∀ e ∈ L, P e) → ∀ L ∈ mergeRound l, ∀ e ∈ L, P e
  | [], h => by simpa [mergeRound] using h
  | [a], h => by simpa [mergeRound] using h
  | a :: b :: rest, h => by
    intro L hL
    rw [mergeRound] at hL
    rcases List.mem_cons.1 hL with rfl | hL
    · exact mem_mergeAdd hP a b (h a (by simp)) (h b (by simp))
    · exact mem_mergeRound hP rest (fun M hM => h M (by simp [hM])) L hL

lemma mem_mergeFuel {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (f : Nat) (l : List (List Ent)), (∀ L ∈ l, ∀ e ∈ L, P e) → ∀ e ∈ mergeFuel f l, P e
  | 0, l, _ => by simp [mergeFuel]
  | f + 1, [], _ => by simp [mergeFuel]
  | f + 1, [a], h => by simpa [mergeFuel] using h a (by simp)
  | f + 1, a :: b :: rest, h => by
    show ∀ e ∈ mergeFuel f (mergeRound (a :: b :: rest)), P e
    exact mem_mergeFuel hP f _ (mem_mergeRound hP _ h)

lemma mem_mergeAll {P : Ent → Prop} (hP : ShapeInv P) (l : List (List Ent))
    (h : ∀ L ∈ l, ∀ e ∈ L, P e) : ∀ e ∈ mergeAll l, P e := mem_mergeFuel hP _ l h

/-! ## `subCoef` -/

/-- `ε_i = (−1)^{i−1}`. -/
def epsI (i : Nat) : Int := if i % 2 = 0 then -1 else 1

lemma subCoef_cons (i : Nat) (l D : List Nat) :
    subCoef (i :: l) D = (if i ∈ D then subCoef l (D.erase i) else 0) + epsI i * subCoef l D := by
  rw [subCoef, epsI]
  congr 1
  · by_cases h : i ∈ D
    · simp [h, List.contains_iff_mem]
    · simp [h, List.contains_iff_mem]
  · by_cases h : i % 2 = 0 <;> simp [h]

@[simp] lemma subCoef_nil_nil : subCoef [] [] = 1 := rfl

@[simp] lemma subCoef_nil_cons (x : Nat) (D : List Nat) : subCoef [] (x :: D) = 0 := rfl

lemma subCoef_nil_of_ne : ∀ {D : List Nat}, D ≠ [] → subCoef [] D = 0
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

/-- `subCoef l D` only depends on the order-free content of `l`. -/
lemma subCoef_perm : ∀ {l₁ l₂ : List Nat}, l₁.Perm l₂ → ∀ D, subCoef l₁ D = subCoef l₂ D := by
  intro l₁ l₂ h
  induction h with
  | nil => intro D; rfl
  | cons a _ ih => intro D; rw [subCoef_cons, subCoef_cons, ih, ih]
  | swap a b l =>
    intro D
    simp only [subCoef_cons]
    by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
    · by_cases hab : a = b
      · subst hab
        simp only [ha, if_true, List.erase_comm]
        try ring
      · have h1 : a ∈ D.erase b := (List.mem_erase_of_ne hab).2 ha
        have h2 : b ∈ D.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
        simp only [ha, hb, h1, h2, if_true, List.erase_comm]
        ring
    · have h2 : ¬ b ∈ D.erase a := fun hc => hb (List.mem_of_mem_erase hc)
      have hab : ¬ a = b := fun h => hb (h ▸ ha)
      have h3 : a ∈ D.erase b := (List.mem_erase_of_ne hab).2 ha
      simp only [ha, hb, h2, h3, if_true, if_false, List.erase_comm]
      ring
    · have h2 : ¬ a ∈ D.erase b := fun hc => ha (List.mem_of_mem_erase hc)
      have hab : ¬ b = a := fun h => ha (h ▸ hb)
      have h3 : b ∈ D.erase a := (List.mem_erase_of_ne hab).2 hb
      simp only [ha, hb, h2, h3, if_true, if_false, List.erase_comm]
      ring
    · have h2 : ¬ b ∈ D.erase a := fun hc => hb (List.mem_of_mem_erase hc)
      have h3 : ¬ a ∈ D.erase b := fun hc => ha (List.mem_of_mem_erase hc)
      simp only [ha, hb, h2, h3, if_false]
      ring
  | trans _ _ ih1 ih2 => intro D; rw [ih1, ih2]

/-- Fewer factors than labels: no term. -/
lemma subCoef_eq_zero_of_length : ∀ (l D : List Nat), l.length < D.length → subCoef l D = 0
  | [], D, h => subCoef_nil_of_ne (by rintro rfl; simp at h)
  | i :: l, D, h => by
    have hh : l.length + 1 < D.length := by simpa using h
    have h1 : l.length < D.length := by omega
    rw [subCoef_cons, subCoef_eq_zero_of_length l D h1]
    by_cases hi : i ∈ D
    · have hlen : (D.erase i).length = D.length - 1 := List.length_erase_of_mem hi
      have h2 : l.length < (D.erase i).length := by omega
      rw [if_pos hi, subCoef_eq_zero_of_length l (D.erase i) h2]
      ring
    · rw [if_neg hi]; ring

/-- A label that no factor carries: no term. -/
lemma subCoef_eq_zero_of_not_mem : ∀ (l D : List Nat) (i : Nat), i ∈ D → i ∉ l →
    subCoef l D = 0
  | [], D, i, hiD, _ => subCoef_nil_of_ne (by rintro rfl; simp at hiD)
  | a :: l, D, i, hiD, hil => by
    have hia : ¬ i = a := fun h => hil (by simp [h])
    have hil' : i ∉ l := fun h => hil (by simp [h])
    rw [subCoef_cons, subCoef_eq_zero_of_not_mem l D i hiD hil']
    by_cases ha : a ∈ D
    · have : i ∈ D.erase a := (List.mem_erase_of_ne hia).2 hiD
      rw [if_pos ha, subCoef_eq_zero_of_not_mem l (D.erase a) i this hil']
      ring
    · rw [if_neg ha]; ring

/-! ## The base-`β` label code -/

/-- `Σ_j v_j b^j`. -/
def valOf (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: v => x + b * valOf b v

/-- The multiplicity vector of labels `s, s+1, …, s+n-1`. -/
def mvecF (s : Nat) (D : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => D.count s :: mvecF (s + 1) D n

lemma mvecF_length (s : Nat) (D : List Nat) : ∀ n, (mvecF s D n).length = n
  | 0 => rfl
  | n + 1 => by simp [mvecF, mvecF_length (s + 1) D n]

lemma mvecF_getD (s : Nat) (D : List Nat) : ∀ (n j : Nat), j < n →
    (mvecF s D n).getD j 0 = D.count (s + j)
  | 0, j, h => absurd h (by omega)
  | n + 1, 0, _ => by simp [mvecF]
  | n + 1, j + 1, h => by
    have : j < n := by omega
    simp only [mvecF, List.getD_cons_succ, mvecF_getD (s + 1) D n j this]
    congr 1
    omega

lemma mvecF_cons_out (D : List Nat) (i : Nat) : ∀ (n s : Nat), (i < s ∨ s + n ≤ i) →
    mvecF s (i :: D) n = mvecF s D n := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    have hne : ¬ i = s := by omega
    have hc : (i :: D).count s = D.count s := by rw [List.count_cons]; simp [hne]
    rw [mvecF, mvecF, hc, ih (s + 1) (by omega)]

lemma valOf_mvecF_cons (b : Nat) (D : List Nat) (i : Nat) : ∀ (n s : Nat), s ≤ i → i < s + n →
    valOf b (mvecF s (i :: D) n) = b ^ (i - s) + valOf b (mvecF s D n) := by
  intro n
  induction n with
  | zero => intro s _ h2; omega
  | succ n ih =>
    intro s h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · -- the substitution `s = i` eliminates `i`
      have hc : (s :: D).count s = D.count s + 1 := by rw [List.count_cons]; simp
      rw [mvecF, mvecF, hc, mvecF_cons_out D s n (s + 1) (Or.inl (by omega)), valOf, valOf]
      simp only [Nat.sub_self, pow_zero]
      omega
    · have hne : ¬ i = s := by omega
      have hc : (i :: D).count s = D.count s := by rw [List.count_cons]; simp [hne]
      have hpow : b ^ (i - s) = b * b ^ (i - (s + 1)) := by
        have : i - s = (i - (s + 1)) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [mvecF, mvecF, hc, valOf, valOf, ih (s + 1) (by omega) (by omega), hpow]
      ring

lemma valOf_append (b : Nat) : ∀ (v w : List Nat),
    valOf b (v ++ w) = valOf b v + b ^ v.length * valOf b w
  | [], w => by simp [valOf]
  | x :: v, w => by
    simp only [List.cons_append, valOf, valOf_append b v w, List.length_cons, pow_succ]
    ring

lemma valOf_inj (b : Nat) (hb : 0 < b) : ∀ (v w : List Nat), v.length = w.length →
    (∀ x ∈ v, x < b) → (∀ x ∈ w, x < b) → valOf b v = valOf b w → v = w
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hlen, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _ => absurd hlen (by simp)
  | x :: v, y :: w, hlen, hv, hw, h => by
    have hx : x < b := hv x (by simp)
    have hy : y < b := hw y (by simp)
    simp only [valOf] at h
    have hxy : x = y := by
      have h1 := Nat.add_mul_mod_self_left x b (valOf b v)
      have h2 := Nat.add_mul_mod_self_left y b (valOf b w)
      rw [h, h2, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
      exact h1.symm
    have hrest : valOf b v = valOf b w :=
      Nat.eq_of_mul_eq_mul_left hb (by omega)
    rw [hxy, valOf_inj b hb v w (by simpa using hlen) (fun z hz => hv z (by simp [hz]))
      (fun z hz => hw z (by simp [hz])) hrest]

end JSP773.TriC1
