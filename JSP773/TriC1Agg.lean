import JSP773.TriC1Exp

/-!
# Appendix C: the soundness bridge, the row aggregation (task T8, part 4)

Stage 0 of the checker (`aggK`, `zOf`) replaces the rows of one `B_k` by a single big integer
`z_k`, carried as a sign and a magnitude; here that is identified with the specification's
`rowAgg`.  Stage 1 (`rowsET`, `buildET`) scales the hoisted expansion table by `z_k` and merges;
the result is identified with the per-term sum of `specCoef`.
-/

namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

/-! ## Generic list facts -/

lemma foldl_add_eq_sum {α : Type*} (f : α → Int) : ∀ (l : List α) (z : Int),
    l.foldl (fun acc x => acc + f x) z = z + (l.map f).sum
  | [], z => by simp
  | x :: l, z => by
    rw [List.foldl_cons, foldl_add_eq_sum f l (z + f x), List.map_cons, List.sum_cons]
    ring

/-- `Σ φ e` over a list of entries: the shape in which `checkScan` is read. -/
def sumBy (φ : Ent → Int) : List Ent → Int
  | [] => 0
  | e :: es => φ e + sumBy φ es

@[simp] lemma sumBy_nil (φ : Ent → Int) : sumBy φ [] = 0 := rfl

@[simp] lemma sumBy_cons (φ : Ent → Int) (e : Ent) (es : List Ent) :
    sumBy φ (e :: es) = φ e + sumBy φ es := rfl

/-! ## The power tables -/

lemma powList_length (b : Nat) : ∀ n, (powList b n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [powList, List.length_append, powList_length b n]

lemma powList_get (b : Nat) : ∀ (n i : Nat), i ≤ n → (powList b n)[i]? = some (b ^ i)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, i, h => by
    have hlen : (powList b n).length = n + 1 := powList_length b n
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · rw [powList, List.getElem?_append_left (by omega), powList_get b n i (by omega)]
    · have hin : i = n + 1 := by omega
      subst hin
      have hn : (powList b n).getD n 1 = b ^ n := by
        rw [List.getD_eq_getElem?_getD, powList_get b n n (le_refl n)]
        rfl
      rw [powList, List.getElem?_append_right (by omega), hlen, hn]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
      rw [pow_succ]

lemma powList_getD (b : Nat) (n i : Nat) (h : i ≤ n) : (powList b n).getD i 0 = b ^ i := by
  rw [List.getD_eq_getElem?_getD, powList_get b n i h]
  rfl

lemma mem_pqList {w X Y p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpw : p ≤ w) (hqw : q ≤ w)
    (hlt : X * p + Y * q < w) : (p, q) ∈ pqList w X Y := by
  have hp' : p - 1 + 1 = p := by omega
  have hq' : q - 1 + 1 = q := by omega
  rw [pqList, List.mem_flatMap]
  refine ⟨p - 1, List.mem_range.2 (by omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨q - 1, List.mem_range.2 (by omega), ?_⟩
  rw [if_pos (by rw [hp', hq']; exact hlt), hp', hq']

/-! ## Stage 0: the row aggregate -/

/-- The factor a row contributes, as an `Int` (the `fac` of `rowAgg`). -/
def facI (center : Bool) (sBase aBase Z a : Nat) : Int :=
  if center then (if sBase + 2 * a == Z then 1 else 0)
  else if Z < aBase then 0 else (binom a (Z - aBase) : Int)

lemma facTab_getD (center : Bool) (sBase aBase Z bound a : Nat) (ha : a ≤ bound) :
    (((facTab center sBase aBase Z bound).getD a 0 : Nat) : Int)
      = facI center sBase aBase Z a := by
  have h : (facTab center sBase aBase Z bound)[a]? =
      some (if center then (if sBase + 2 * a == Z then 1 else 0)
        else if Z < aBase then 0 else binom a (Z - aBase)) := by
    rw [facTab, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  rw [List.getD_eq_getElem?_getD, h, facI]
  cases center
  · by_cases hz : Z < aBase <;> simp [hz]
  · by_cases hz : sBase + 2 * a == Z <;> simp [hz]

lemma aggK_spec (fTab gTab : List Nat) : ∀ (rs : List Row) (P N : Nat),
    (((aggK fTab gTab rs P N).1 : Int) - ((aggK fTab gTab rs P N).2 : Int))
      = ((P : Int) - N) + (rs.map (fun r => ((r.cp : Int) - r.cn)
          * ((fTab.getD r.a 0 : Nat) : Int) * ((gTab.getD r.b 0 : Nat) : Int))).sum
  | [], P, N => by simp [aggK]
  | r :: rs, P, N => by
    rw [aggK]
    by_cases hc : (fTab.getD r.a 0) * (gTab.getD r.b 0) == 0
    · have hc' : (fTab.getD r.a 0) * (gTab.getD r.b 0) = 0 := by simpa using hc
      have hz : ((r.cp : Int) - r.cn) * ((fTab.getD r.a 0 : Nat) : Int)
          * ((gTab.getD r.b 0 : Nat) : Int) = 0 := by
        rcases Nat.mul_eq_zero.1 hc' with h | h <;> rw [h] <;> simp
      rw [if_pos hc, aggK_spec fTab gTab rs P N, List.map_cons, List.sum_cons, hz]
      ring
    · rw [if_neg hc, aggK_spec fTab gTab rs _ _, List.map_cons, List.sum_cons]
      push_cast
      ring

/-- The aggregate `z_k` as an `Int`. -/
def zVal (z : Bool × Nat) : Int := if z.1 then -(z.2 : Int) else (z.2 : Int)

/-- `rowAgg` with the jet and its rows passed explicitly. -/
def rowAggJ (c : Cert) (centF centG : Bool) (X Y : Nat) (j : Jet) (rs : List Row) : Int :=
  (rs.foldl (fun acc r => acc + ((r.cp : Int) - r.cn) * facI centF c.s c.A X r.a
      * facI centG c.t0 c.B Y r.b) 0)
    * ((if centF then (-2 : Int) ^ j.u else 1) * (if centG then (-2 : Int) ^ j.v else 1))

lemma rowAgg_eq (c : Cert) (centF centG : Bool) (X Y k : Nat) :
    rowAgg c centF centG X Y k
      = rowAggJ c centF centG X Y (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k []) := by
  simp only [rowAgg, rowAggJ, facI]
  ring

lemma zOf_eq (centF centG : Bool) (fTab gTab : List Nat) (j : Jet) (rs : List Row) :
    zOf centF centG fTab gTab j rs =
      (xor (decide ((aggK fTab gTab rs 0 0).1 < (aggK fTab gTab rs 0 0).2))
          ((((if centF then j.u else 0) + (if centG then j.v else 0)) % 2) == 1),
        (if (aggK fTab gTab rs 0 0).2 ≤ (aggK fTab gTab rs 0 0).1
            then (aggK fTab gTab rs 0 0).1 - (aggK fTab gTab rs 0 0).2
            else (aggK fTab gTab rs 0 0).2 - (aggK fTab gTab rs 0 0).1)
          * ((if centF then 1 <<< j.u else 1) * (if centG then 1 <<< j.v else 1))) := rfl

lemma neg_one_pow_mod (u : Nat) : ((-1 : Int)) ^ u = if u % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd u with h | h
  · rw [h.neg_one_pow, if_neg (by rw [Nat.even_iff] at h; omega)]
  · rw [h.neg_one_pow, if_pos (by rwa [Nat.odd_iff] at h)]

lemma neg_two_pow (n : Nat) :
    ((-2 : Int)) ^ n = (if n % 2 = 1 then -1 else 1) * ((2 ^ n : Nat) : Int) := by
  rw [show (-2 : Int) = (-1) * 2 by ring, mul_pow, neg_one_pow_mod]
  push_cast
  ring

lemma cast_ite_mul (sgn : Bool) (mag mul : Nat) :
    (if sgn then -((mag * mul : Nat) : Int) else ((mag * mul : Nat) : Int))
      = (if sgn then -(mag : Int) else (mag : Int)) * (mul : Int) := by
  cases sgn
  · show ((mag * mul : Nat) : Int) = (mag : Int) * (mul : Int)
    push_cast; ring
  · show -((mag * mul : Nat) : Int) = -(mag : Int) * (mul : Int)
    push_cast; ring

lemma sign_mag (P N par : Nat) :
    (if xor (decide (P < N)) (par == 1) then
        -(((if N ≤ P then P - N else N - P) : Nat) : Int)
      else (((if N ≤ P then P - N else N - P) : Nat) : Int))
      = ((P : Int) - N) * (if par = 1 then -1 else 1) := by
  by_cases h1 : P < N
  · have e1 : decide (P < N) = true := decide_eq_true h1
    have e3 : ¬ N ≤ P := by omega
    by_cases h2 : par = 1
    · have e2 : (par == 1) = true := beq_iff_eq.2 h2
      rw [e1, e2, if_neg e3, if_pos h2]
      show ((N - P : Nat) : Int) = _
      omega
    · have e2 : (par == 1) = false := beq_eq_false_iff_ne.2 h2
      rw [e1, e2, if_neg e3, if_neg h2]
      show -((N - P : Nat) : Int) = _
      omega
  · have e1 : decide (P < N) = false := decide_eq_false h1
    have e3 : N ≤ P := by omega
    by_cases h2 : par = 1
    · have e2 : (par == 1) = true := beq_iff_eq.2 h2
      rw [e1, e2, if_pos e3, if_pos h2]
      show -((P - N : Nat) : Int) = _
      omega
    · have e2 : (par == 1) = false := beq_eq_false_iff_ne.2 h2
      rw [e1, e2, if_pos e3, if_neg h2]
      show ((P - N : Nat) : Int) = _
      omega

lemma mul_sign_pow (centF centG : Bool) (u v : Nat) :
    (if centF then (-2 : Int) ^ u else 1) * (if centG then (-2 : Int) ^ v else 1)
      = (if (((if centF then u else 0) + (if centG then v else 0)) % 2 = 1) then -1 else 1)
        * (((if centF then 1 <<< u else 1) * (if centG then 1 <<< v else 1) : Nat) : Int) := by
  have hp2 : ∀ (cond : Bool) (n : Nat), (if cond then (-2 : Int) ^ n else 1)
      = (-2 : Int) ^ (if cond then n else 0) := by
    intro cond n; cases cond <;> simp
  have hsl : ∀ (cond : Bool) (n : Nat), ((if cond then (1 <<< n) else 1 : Nat))
      = 2 ^ (if cond then n else 0) := by
    intro cond n; cases cond <;> simp [Nat.shiftLeft_eq]
  rw [hp2, hp2, hsl, hsl, ← pow_add, neg_two_pow]
  push_cast
  rw [pow_add]

/-- **Stage 0 computes the specification's `rowAgg`.** -/
lemma zVal_zOf (hWF : WF c) (centF centG : Bool) (X Y : Nat) (j : Jet) (rs : List Row)
    (hrs : ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w) :
    zVal (zOf centF centG (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) j rs)
      = rowAggJ c centF centG X Y j rs := by
  have hrow : (((aggK (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) rs 0 0).1 : Int)
        - ((aggK (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) rs 0 0).2 : Int))
      = (rs.foldl (fun acc r => acc + ((r.cp : Int) - r.cn) * facI centF c.s c.A X r.a
          * facI centG c.t0 c.B Y r.b) 0) := by
    rw [aggK_spec, foldl_add_eq_sum]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    obtain ⟨ha, hb⟩ := hrs r hr
    rw [facTab_getD _ _ _ _ _ _ ha, facTab_getD _ _ _ _ _ _ hb]
  rw [zVal, zOf_eq, cast_ite_mul, sign_mag, hrow, rowAggJ, mul_sign_pow]
  ring

/-! ## Stage 1: scaling the table and merging -/

/-- The weight `checkScan` gives an entry, as a function of its sort key alone. -/
def wtψ (g : Nat) (pT qT : List Nat) (key : Nat) : Int :=
  if key / 1024 = g then ((pT.getD (key / 32 % 32) 0 * qT.getD (key % 32) 0 : Nat) : Int) else 0

lemma wtψ_kOf {w u0 v0 p q : Nat} (hw : w < 32) (hu : u0 ≤ w) (hv : v0 ≤ w) (D₁ D₂ : List Nat) :
    wtψ (codeOf c D₁ D₂) (powList p w) (powList q w) (kOf c u0 v0 D₁ D₂)
      = (p : Int) ^ (u0 - D₁.length) * (q : Int) ^ (v0 - D₂.length) := by
  have h1 : (kOf c u0 v0 D₁ D₂) / 1024 = codeOf c D₁ D₂ := by rw [kOf]; omega
  have h2 : (kOf c u0 v0 D₁ D₂) / 32 % 32 = u0 - D₁.length := by rw [kOf]; omega
  have h3 : (kOf c u0 v0 D₁ D₂) % 32 = v0 - D₂.length := by rw [kOf]; omega
  rw [wtψ, if_pos h1, h2, h3, powList_getD p w _ (by omega), powList_getD q w _ (by omega)]
  push_cast
  ring

/-- Under the structural invariant only the entries of the target class contribute. -/
lemma denK_eq_coefK {capT u0 v0 n₁ n₂ : Nat} (ctx : Ctx c capT u0 v0) {D₁ D₂ : List Nat}
    (ht : Tgt c capT u0 v0 D₁ D₂) (pT qT : List Nat) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c capT u0 v0 n₁ n₂ e) →
      denK (wtψ (codeOf c D₁ D₂) pT qT) L
        = wtψ (codeOf c D₁ D₂) pT qT (kOf c u0 v0 D₁ D₂) * coefK (kOf c u0 v0 D₁ D₂) L
  | [], _ => by simp
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c capT u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
    have hu32 : e.u2 < 32 := by rw [h8]; have := ctx.hu0; omega
    have hv32 : e.v2 < 32 := by rw [h9]; have := ctx.hv0; omega
    have hdiv : e.key / 1024 = e.grp := by rw [h10]; omega
    rw [denK_cons, coefK_cons, denK_eq_coefK ctx ht pT qT es hes]
    by_cases hm : e.key = kOf c u0 v0 D₁ D₂
    · rw [if_pos hm, hm]
      ring
    · rw [if_neg hm]
      have hz : wtψ (codeOf c D₁ D₂) pT qT e.key = 0 := by
        rw [wtψ, if_neg]
        rw [hdiv, h6]
        intro hc
        exact hm ((key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 ht).2
          (codeOf_inj ctx.wf h1 h2 ht.lab₁ ht.lab₂ (by have := ctx.hcap; omega)
            (by have := ctx.hcap; have := ht.sum; omega) hc))
      rw [hz]
      ring

lemma normL_filterCap : ∀ (cap : Nat) (L : List Ent), NormL L → NormL (filterCap cap L) :=
  fun cap L h x hx => h x (mem_filterCap cap L hx)

/-- Truncating at a `cap` that still admits the target class does not change its coefficient. -/
lemma coefK_filterCap {capT cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c capT u0 v0) {D₁ D₂ : List Nat}
    (ht : Tgt c capT u0 v0 D₁ D₂) (hsum : D₁.sum + D₂.sum ≤ cap) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c capT u0 v0 n₁ n₂ e) →
      coefK (kOf c u0 v0 D₁ D₂) (filterCap cap L) = coefK (kOf c u0 v0 D₁ D₂) L
  | [], _ => rfl
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c capT u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
    rw [filterCap]
    split
    · rw [coefK_cons, coefK_cons, coefK_filterCap ctx ht hsum es hes]
    · rename_i hdrop
      rw [coefK_filterCap ctx ht hsum es hes, coefK_cons, if_neg, zero_add]
      intro hc
      obtain ⟨p1, p2⟩ := (key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 ht).1 hc
      have q1 : E₁.sum = D₁.sum := p1.sum_eq
      have q2 : E₂.sum = D₂.sum := p2.sum_eq
      omega

/-! ## The per-jet terms -/

/-- The per-jet term of `specCoef`, with the jet and its rows passed explicitly. -/
def specTermJ (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (j : Jet) (rs : List Row) : Int :=
  rowAggJ c centF centG X Y j rs
    * (j.ms.foldl (fun a m => a + ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) 0)
    * (p : Int) ^ (j.u - D₁.length) * (q : Int) ^ (j.v - D₂.length)

def specList (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) :
    List Jet → List (List Row) → Int
  | j :: js, rs :: rss =>
    specTermJ c centF centG X Y p q D₁ D₂ j rs + specList c centF centG X Y p q D₁ D₂ js rss
  | _, _ => 0

lemma map_range_cons (F : Jet → List Row → Int) (j : Jet) (js : List Jet) (rs : List Row)
    (rss : List (List Row)) (n : Nat) :
    (List.range (n + 1)).map (fun k => F ((j :: js).getD k ⟨0, 0, []⟩) ((rs :: rss).getD k []))
      = F j rs :: (List.range n).map (fun k => F (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have hfun : ((fun k => F ((j :: js).getD k ⟨0, 0, []⟩) ((rs :: rss).getD k [])) ∘ Nat.succ)
      = (fun k => F (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) := by
    funext k
    simp only [Function.comp_apply, List.getD_cons_succ]
  rw [hfun]
  simp only [List.getD_cons_zero]

lemma specList_eq_range (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) :
    ∀ (js : List Jet) (rss : List (List Row)), js.length = rss.length →
      specList c centF centG X Y p q D₁ D₂ js rss
        = ((List.range js.length).map (fun k =>
            specTermJ c centF centG X Y p q D₁ D₂ (js.getD k ⟨0, 0, []⟩) (rss.getD k []))).sum
  | [], [], _ => by simp [specList]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | j :: js, rs :: rss, h => by
    rw [specList, specList_eq_range c centF centG X Y p q D₁ D₂ js rss (by simpa using h),
      List.length_cons,
      map_range_cons (fun a b => specTermJ c centF centG X Y p q D₁ D₂ a b) j js rs rss js.length,
      List.sum_cons]

lemma specCoef_eq_range (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) :
    specCoef c centF centG X Y p q D₁ D₂
      = ((List.range c.jets.length).map (fun k =>
          specTermJ c centF centG X Y p q D₁ D₂ (c.jets.getD k ⟨0, 0, []⟩)
            (c.rows.getD k []))).sum := by
  rw [specCoef, foldl_add_eq_sum]
  simp only [zero_add]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  rw [specTermJ, rowAgg_eq]

lemma expandAll_cons (two : Bool) (shF shG : List Nat) (cap : Nat) (j : Jet) (js : List Jet) :
    expandAll two shF shG cap (j :: js) =
      normEnts (expandPoly two shF shG cap j.u j.v j.ms) :: expandAll two shF shG cap js := rfl

/-- **Stage 1 computes the per-jet terms of the specification.** -/
lemma denK_rowsET (hWF : WF c) (two : Bool) (centF centG : Bool) (X Y p q capT cap : Nat)
    (hcapT : capT < c.w) {D₁ D₂ : List Nat} (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂)
    (hsum : D₁.sum + D₂.sum ≤ cap) (hcap : cap ≤ capT) (hone : two = false → D₁ = []) :
    ∀ (js : List Jet) (rss : List (List Row)), js.length = rss.length →
      (∀ j ∈ js, jetWF c j = true) → (∀ rs ∈ rss, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w) →
      ((rowsET centF centG (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) cap
          js rss (expandAll two c.shF c.shG capT js)).map
            (denK (wtψ (codeOf c D₁ D₂) (powList p c.w) (powList q c.w)))).sum
        = specList c centF centG X Y p q D₁ D₂ js rss
  | [], [], _, _, _ => by simp [rowsET, specList]
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)
  | j :: js, rs :: rss, hlen, hjets, hrows => by
    have hIH := denK_rowsET hWF two centF centG X Y p q capT cap hcapT hlab₁ hlab₂ hsum hcap hone
      js rss (by simpa using hlen) (fun x hx => hjets x (by simp [hx]))
      (fun x hx => hrows x (by simp [hx]))
    obtain ⟨hju, hjv, hjms⟩ := jetWF_spec (hjets j (by simp))
    have hrs : ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w := hrows rs (by simp)
    have hzv := zVal_zOf hWF centF centG X Y j rs hrs
    have ctx : Ctx c capT j.u j.v := ⟨hWF, by have := hWF.w32; omega, by have := hWF.w32; omega,
      hcapT⟩
    have ht : Tgt c capT j.u j.v D₁ D₂ := ⟨hlab₁, hlab₂, by omega⟩
    have hexp := expandPoly_spec ctx two j.ms
      (fun m hm => ⟨(hjms m hm).1, (hjms m hm).2.1, (hjms m hm).2.2.1, (hjms m hm).2.2.2⟩)
    rw [expandAll_cons, rowsET, specList]
    split
    · -- the aggregate vanishes: no entry, and the specification's term is zero too
      rename_i hz
      have hz0 : (zOf centF centG (facTab centF c.s c.A X c.w)
          (facTab centG c.t0 c.B Y c.w) j rs).2 = 0 := by simpa using hz
      have : rowAggJ c centF centG X Y j rs = 0 := by
        rw [← hzv, zVal, hz0]
        split <;> simp
      rw [hIH, specTermJ, this]
      ring
    · rename_i hz
      have hnorm : NormL (filterCap cap (normEnts (expandPoly two c.shF c.shG capT j.u j.v j.ms)))
        := normL_filterCap _ _ (normEnts_norm _)
      have hstr : ∀ e ∈ filterCap cap (normEnts (expandPoly two c.shF c.shG capT j.u j.v j.ms)),
          EntOK c capT j.u j.v j.u j.v e := by
        intro e he
        exact mem_normEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ hexp.1 e
          (mem_filterCap _ _ he)
      rw [List.map_cons, List.sum_cons, hIH, denK_scaleEnts _ _ _ _ hnorm]
      have hzz : (if (zOf centF centG (facTab centF c.s c.A X c.w)
            (facTab centG c.t0 c.B Y c.w) j rs).1
          then -(((zOf centF centG (facTab centF c.s c.A X c.w)
            (facTab centG c.t0 c.B Y c.w) j rs).2 : Int))
          else (((zOf centF centG (facTab centF c.s c.A X c.w)
            (facTab centG c.t0 c.B Y c.w) j rs).2 : Int)))
          = rowAggJ c centF centG X Y j rs := hzv
      rw [hzz, denK_eq_coefK ctx ht _ _ _ hstr,
        coefK_filterCap ctx ht hsum _
          (mem_normEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ hexp.1),
        show coefK (kOf c j.u j.v D₁ D₂) (normEnts (expandPoly two c.shF c.shG capT j.u j.v j.ms))
            = coefK (kOf c j.u j.v D₁ D₂) (expandPoly two c.shF c.shG capT j.u j.v j.ms) from
          denK_normEnts _ _,
        hexp.2 D₁ D₂ ht hone,
        wtψ_kOf (by have := hWF.w32; omega) hju hjv D₁ D₂, specTermJ,
        foldl_add_eq_sum (fun m : Mono => ((m.zp : Int) - m.zn) * subCoef m.c D₁
          * subCoef m.d D₂)]
      simp only [zero_add]
      ring

end JSP773.TriC1
