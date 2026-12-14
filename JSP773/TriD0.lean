import JSP773.TriC6Core
import JSP773.TriC9Chk

/-!
# The manuscript's general §5 format: the computable layer

`JSP773.TriC0`–`TriC9` formalise Appendix C in the `(3, 3)` normalisation: the grid is `{1, 0, −1}`
in the coordinate `f = F + 2`, the two kinds of level are folded into a `Bool` (`centF`), a
certificate row carries `f^{2a}`, and the main class is baked in as `(I, J) = (−1, 1)`.  The
manuscript's general §5 format — `src/data/verify_small.py`, `src/data/small-identities.json`, 144
explicit invariant differentials for 21 pairs of lengths — is a **different normalisation**:

* the grid has `k` levels `v = 2i+1−k` with residues `R = (−1)^i C(k−1, i)` in the coordinate
  `f = 2F + k + 1` (`JSP773.TriC9.gridV`, `gridR`);
* each level carries its own prefactor exponent (`JSP773.TriC9.gridE`): `J`'s prefactor is
  `∏_i (f − v_i)^{e_i}`, of total degree `JSP773.TriC9.preLev` (`verify_small.py`'s `xf`);
* a row carries `f^a`, not `f^{2a}`, so the row class is `JSP773.TriC9.rowIG`, not
  `JSP773.TriC3.rowI`;
* the per-monomial factor of the leading coefficient is `C^u E^v (−A)^{Σc−u} (−B)^{Σr−v}` with
  `A = k−1` and `C = Σ_i R_i v_i^A`, in place of `JSP773.TriC3.monoCoef`'s `(−1)^{u+v}`;
* `(I, J)` is per-identity, not `(−1, 1)`.

This file is the **computable** half of that format, in the style of `JSP773.TriC0`,
`JSP773.TriC3Core`, `JSP773.TriC6Core` and `JSP773.TriC9Chk`: no `import Mathlib`, so a generated
data module can discharge each check by `decide +kernel`.  Soundness is in `JSP773/TriD1.lean`
(the differential) and `JSP773/TriD2.lean` (the exclusion theorems).  Nothing here touches the
`(3, 3)` chain: `JSP773.TriC4.marks_low` and every other proved statement is untouched, and
`JSP773/TriC9Grid.lean` is not edited.

## The side specification

One side of an identity is described by a `SideG`: the list of its levels as
`(value, residue, prefactor exponent)` triples, the vanishing order `dA = A = k−1` of the grid's
moments, the leading moment `cLead = Σ_i R_i v_i^A`, the prefactor degree `pre`, and the **row
stride** `str` (`1` in the general format, `2` in the triples format, where a row carries
`f^{2a}`).  `sideOK` checks the whole specification by `decide`, including the partial-fraction
identity `Σ_i R_i ∏_{j≠i}(y − v_j) = cLead`, which is the only property of the grid the analytic
layer uses (`JSP773.TriD.ellG_leadInf`).  Keeping the level list as *data* is what makes both
coordinates instances of one layer: `triSide` (Appendix C's `{1, 0, −1}`) and `gridSide` (the
manuscript's `gridV`) are both `SideG`s, and no rescaling `f ↦ 2f` is involved.
-/

namespace JSP773.TriD

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

/-! ## The side specification -/

/-- **One side of a general-format identity.**  `levs` lists the grid levels as
`(value v, residue R, prefactor exponent e)`; `dA` is `A = k − 1`; `cLead` is the leading moment
`Σ_i R_i v_i^A`; `pre` is the prefactor degree `Σ_i e_i` (`verify_small.py`'s `xf`); `str` is the
row stride (`1` general, `2` triples). -/
structure SideG where
  levs : List (Int × Int × Nat)
  dA : Nat
  cLead : Int
  pre : Int
  str : Nat

/-- The `(value, residue)` pairs of the levels. -/
def levVR (S : SideG) : List (Int × Int) := S.levs.map (fun l => (l.1, l.2.1))

/-- The prefactor exponents of the levels. -/
def levExp (S : SideG) : List Nat := S.levs.map (fun l => l.2.2)

/-- The partial fraction `Σ_i R_i / (y − v_i)` as a pair of integer coefficient lists
`(numerator, denominator)`: `pfPair` returns `(Σ_i R_i ∏_{j≠i}(y − v_j), ∏_j (y − v_j))`. -/
def pfPair : List (Int × Int) → List Int × List Int
  | [] => ([0], [1])
  | (v, r) :: rest =>
      (addU (scaleU r (pfPair rest).2) (mulU (pfPair rest).1 [-v, 1]),
        mulU [-v, 1] (pfPair rest).2)

/-- `Σ_i R_i ∏_{j≠i}(y − v_j)`, as a coefficient list. -/
def pfNum (S : SideG) : List Int := (pfPair (levVR S)).1

/-- `∏_j (y − v_j)`, as a coefficient list. -/
def pfDen (S : SideG) : List Int := (pfPair (levVR S)).2

/-- `p` is the constant `c` (trailing zeros allowed, as `addU` pads). -/
def isConstU (p : List Int) (c : Int) : Bool :=
  match p with
  | [] => decide (c = 0)
  | x :: q => (x == c) && q.all (fun a => a == 0)

/-- **The side check.**  `1 ≤ A`, exactly `A + 1` levels, every prefactor exponent positive (so
that the prefactor vanishes at every marked value — the general-format form of `JSP773.TriC3`'s
`1 ≤ s ∧ 1 ≤ A`, which an even `k` *fails*, its `s` being `0`), a positive stride, the declared
prefactor degree, and the partial-fraction identity with a nonzero leading moment. -/
def sideOK (S : SideG) : Bool :=
  decide (1 ≤ S.dA) && decide (S.levs.length = S.dA + 1) && decide (1 ≤ S.str) &&
    decide ((natSum (levExp S) : Int) = S.pre) && (levExp S).all (fun e => decide (1 ≤ e)) &&
    isConstU (pfNum S) S.cLead && decide (S.cLead ≠ 0)

/-! ## The row classes of the general format -/

/-- `i = A·u − xf − str·a`: the exponent of `λ⁻¹` carried by a row.  With `str = 1` and
`pre = JSP773.TriC9.preLev c.s c.A k` this is `JSP773.TriC9.rowIG c k u a`; with `str = 2` and
`pre = c.s + 2·c.A` it is `JSP773.TriC3.rowI c u a` (see `JSP773/TriD1.lean`). -/
def sideI (S : SideG) (u a : Nat) : Int :=
  (S.dA : Int) * (u : Int) - S.pre - (S.str : Int) * (a : Int)

/-- The classes `(i, j)` of the certificate's rows, with multiplicity, in storage order. -/
def classesGoG (S T : SideG) : List Jet → List (List Row) → List (Int × Int)
  | jt :: js, rs :: rss =>
      rs.map (fun r => (sideI S jt.u r.a, sideI T jt.v r.b)) ++ classesGoG S T js rss
  | _, _ => []

/-- The classes `(i, j)` of the certificate's rows, with multiplicity. -/
def rowClassesG (c : Cert) (S T : SideG) : List (Int × Int) := classesGoG S T c.jets c.rows

/-! ## The general class polynomial -/

/-- **The per-monomial coefficient of the general format**:
`C · z · (w!/∏(ν−1)!) · C_f^u C_g^v (−A)^{Σc−u} (−B)^{Σd−v}`, `verify_small.py:infinity`'s `val`.
`JSP773.TriC3.monoCoef`'s `(−1)^{u+v}` is the `(3, 3)` case, where `A = B = C_f = C_g = 2`: there
`2^{u+v}(−2)^{Σc−u}(−2)^{Σd−v} = (−2)^w (−1)^{u+v}` because `Σc + Σd = w`. -/
def monoCoefG (fw : Nat) (S T : SideG) (u v : Nat) (C : Int) (m : Mono) : Int :=
  C * ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int)
    * S.cLead ^ u * T.cLead ^ v
    * (-(S.dA : Int)) ^ (natSum m.c - u) * (-(T.dA : Int)) ^ (natSum m.d - v)

/-- Accumulate the monomials of one `B_k`, each placed at index `Σd`. -/
def monoAddG (fw : Nat) (S T : SideG) (u v : Nat) (C : Int) :
    List Mono → List Int → List Int
  | [], acc => acc
  | m :: ms, acc =>
      monoAddG fw S T u v C ms (addAt (natSum m.d) (monoCoefG fw S T u v C m) acc)

/-- Accumulate every row of class `(I, J)` over the groups of the certificate. -/
def classGoG (S T : SideG) (fw : Nat) (I J : Int) :
    List Jet → List (List Row) → List Int → List Int
  | jt :: js, rs :: rss, acc =>
      classGoG S T fw I J js rss
        (rs.foldl
          (fun ac r =>
            if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
              monoAddG fw S T jt.u jt.v ((r.cp : Int) - (r.cn : Int)) jt.ms ac
            else ac)
          acc)
  | _, _, acc => acc

/-- **The general class polynomial**, of length `c.w + 1` and indexed by `Σd`: the `sums[i, j]`
list of `verify_small.py:infinity`.  `JSP773.TriC3.classPoly c (−1) 1` is the `(3, 3)` case up to
the global `(−2)^w` that `JSP773.TriC6.leadInf_Jval` carries separately. -/
def classPolyG (c : Cert) (S T : SideG) (I J : Int) : List Int :=
  classGoG S T (facN c.w) I J c.jets c.rows (zeros (c.w + 1))

/-! ### The denotation of `classPolyG` -/

/-- One `B_k`'s contribution, as a value rather than as a coefficient list. -/
def monoSpecG (fw : Nat) (S T : SideG) (u v : Nat) (C M N : Int) : List Mono → Int
  | [] => 0
  | m :: ms =>
      monoCoefG fw S T u v C m * N ^ natSum m.d * M ^ natSum m.c
        + monoSpecG fw S T u v C M N ms

/-- The contribution of the rows of one group that lie in the class `(I, J)`. -/
def rowsSpecG (S T : SideG) (fw : Nat) (I J M N : Int) (jt : Jet) : List Row → Int
  | [] => 0
  | r :: rs =>
      (if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
        monoSpecG fw S T jt.u jt.v ((r.cp : Int) - (r.cn : Int)) M N jt.ms
      else 0) + rowsSpecG S T fw I J M N jt rs

/-- The contribution of all groups. -/
def classSpecG (S T : SideG) (fw : Nat) (I J M N : Int) :
    List Jet → List (List Row) → Int
  | jt :: js, rs :: rss =>
      rowsSpecG S T fw I J M N jt rs + classSpecG S T fw I J M N js rss
  | _, _ => 0

/-- **The value of the general class polynomial at the slope `N/M`.** -/
def classValG (c : Cert) (S T : SideG) (I J M N : Int) : Int :=
  classSpecG S T (facN c.w) I J M N c.jets c.rows

/-! ## The certificate check and the three slope checks -/

/-- Well-formedness of a certificate for the general format.  `JSP773.TriC3.certWF3` cannot be
reused: it demands `1 ≤ c.s` and `1 ≤ c.t0`, and the general data has `c.s = 0` whenever `k` is
even (the pairs `(4, 3)` and `(6, 3)`) and `c.t0 = 0` for `(5, 4)`.  The positivity that is really
needed — every *level* exponent `≥ 1` — is checked by `sideOK` instead. -/
def certWFG (c : Cert) : Bool :=
  decide (1 ≤ c.w) && decide (1 ≤ c.o) && decide (c.rows.length = c.jets.length) &&
    jetsWF c.w c.o c.jets

/-- **The slack check on a nondegenerate closed range** `[ln/ld, hn/hd]`, main class `(I, J)`. -/
def slackOKG (c : Cert) (S T : SideG) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && (rowClassesG c S T).all (pairSlackOK ln ld hn hd I J)

/-- **The slack check at a single closed slope** `xn/xd` (75 of the manuscript's 103 closed
endpoints are single points; 9 of the 48 identities of the five pairs that only the general route
can settle). -/
def ptSlackOKG (c : Cert) (S T : SideG) (I J xn xd : Int) : Bool :=
  decide (0 < xd) && (rowClassesG c S T).all (pointSlack xn xd I J)

/-- **`noroot` for the general format**: the main class polynomial has no zero on the closed
slope range (the Bernstein sign test of `JSP773.TriC3.bern`). -/
def norootOKG (c : Cert) (S T : SideG) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && sameSign (bern hd ld hn ln (classPolyG c S T I J))

/-- **`ends` for the general format**: at the closed endpoint `xn/xd`, `others` lists every class
other than `(I, J)` that ties for the leading degree, and each of them vanishes there. -/
def endsOKG (c : Cert) (S T : SideG) (I J xn xd : Int) (others : List (Int × Int)) : Bool :=
  (rowClassesG c S T).all
      (fun x => !tiesAt xn xd I J x || eqPair x (I, J) || others.any (eqPair x)) &&
    others.all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0))

/-- **The positivity check on a half-open range** `ρ ∈ [ln/ld, hn/hd)`: `0 < I + J·L` and
`0 ≤ I + J·H` (`verify_small.py:infinity`'s `assert I+J*H >= 0` together with its
`if not left_open: assert I+J*L > 0`).  This is what replaces `n − m > 0` for a general main class.
`I + J·H = 0` really occurs — e.g. the `(7, 3)` identity of `JSP773/Cert/TriDSmall.lean`, where
`H = 17/8` and `(I, J) = (17, −8)` — so the right end must be allowed to be slack. -/
def posOKG (ln ld hn hd I J : Int) : Bool :=
  decide (0 < ld * I + ln * J) && decide (0 ≤ hd * I + hn * J)

/-- **The positivity check on a fully open range** `ρ ∈ (ln/ld, hn/hd)` (the 11 `left_open`
identities of the five pairs): both ends slack, but not both zero —
`verify_small.py:infinity`'s `assert I+J*(L+H)/2 > 0`. -/
def posOKGopen (ln ld hn hd I J : Int) : Bool :=
  decide (0 ≤ ld * I + ln * J) && decide (0 ≤ hd * I + hn * J) &&
    decide (0 < (ld * I + ln * J) + (hd * I + hn * J))

/-! ## The two side instances

Both are plain data, so a `Mathlib`-free data module can discharge `sideOK` for them by
`decide +kernel`. -/

/-- **Appendix C's own side**: the grid `{1, 0, −1}` with residues `{1, −2, 1}`, prefactor
`f^s (f²−1)^A`, and **stride `2`** (a row carries `f^{2a}`). -/
def triSide (s A : Nat) : SideG :=
  ⟨[(1, 1, A), (0, -2, s), (-1, 1, A)], 2, 2, (s : Int) + 2 * (A : Int), 2⟩

/-- **The manuscript's own side** at length `k` with outer exponent `aB` and centre exponent `sB`:
the grid `JSP773.TriC9.gridV`, residues `gridR`, level exponents `gridE`, prefactor degree
`preLev`, leading moment `(−2)^{k−1}(k−1)!`, and stride `1`. -/
def gridSideOf (sB aB k : Nat) : SideG :=
  ⟨(List.range k).map (fun i => (gridV k i, gridR k i, gridE sB aB k i)),
    k - 1, (-2 : Int) ^ (k - 1) * ((facN (k - 1) : Nat) : Int), preLev sB aB k, 1⟩

/-- The `f` side of a general identity: `marks(k, c.A, c.s)` of `verify_small.py`. -/
def gridSideF (c : Cert) (k : Nat) : SideG := gridSideOf c.s c.A k

/-- The `g` side of a general identity: `marks(ℓ, c.B, c.t0)` of `verify_small.py`. -/
def gridSideG (c : Cert) (l : Nat) : SideG := gridSideOf c.t0 c.B l

/-! ## Gluing lemmas for chunked kernel replays

(Cloud ruling of 2026-12-14: a chunked replay must be joined back by a lemma.) -/

/-- **Gluing lemma** for a chunked replay of `slackOKG`/`ptSlackOKG`'s row scan. -/
theorem all_pairSlack_append (ln ld hn hd I J : Int) (a b : List (Int × Int)) :
    (a ++ b).all (pairSlackOK ln ld hn hd I J)
      = (a.all (pairSlackOK ln ld hn hd I J) && b.all (pairSlackOK ln ld hn hd I J)) :=
  List.all_append

/-- **Gluing lemma** for a chunked replay of `endsOKG`'s `others` scan. -/
theorem endsOthers_append (c : Cert) (S T : SideG) (xn xd : Int) (a b : List (Int × Int)) :
    (a ++ b).all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0))
      = ((a.all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0)))
          && (b.all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0)))) :=
  List.all_append

/-- **Gluing lemma** for a chunked replay of the class list along the certificate's jet blocks:
the classes of a concatenated certificate are the concatenation of the classes. -/
theorem classesGoG_append (S T : SideG) : ∀ (js1 : List Jet) (rss1 : List (List Row)),
    js1.length = rss1.length → ∀ (js2 : List Jet) (rss2 : List (List Row)),
      classesGoG S T (js1 ++ js2) (rss1 ++ rss2)
        = classesGoG S T js1 rss1 ++ classesGoG S T js2 rss2
  | [], [], _, js2, rss2 => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | jt :: js1, rs :: rss1, h, js2, rss2 => by
    have h' : js1.length = rss1.length := by simpa using h
    rw [List.cons_append, List.cons_append, classesGoG, classesGoG,
      classesGoG_append S T js1 rss1 h' js2 rss2, List.append_assoc]

/-- **Gluing lemma** for a chunked replay of `classPolyG`'s accumulation along the jet blocks. -/
theorem classGoG_append (S T : SideG) (fw : Nat) (I J : Int) :
    ∀ (js1 : List Jet) (rss1 : List (List Row)), js1.length = rss1.length →
      ∀ (js2 : List Jet) (rss2 : List (List Row)) (acc : List Int),
        classGoG S T fw I J (js1 ++ js2) (rss1 ++ rss2) acc
          = classGoG S T fw I J js2 rss2 (classGoG S T fw I J js1 rss1 acc)
  | [], [], _, js2, rss2, acc => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | jt :: js1, rs :: rss1, h, js2, rss2, acc => by
    have h' : js1.length = rss1.length := by simpa using h
    rw [List.cons_append, List.cons_append, classGoG, classGoG,
      classGoG_append S T fw I J js1 rss1 h' js2 rss2]

/-- **Gluing lemma** for a chunked replay of the level scan of `sideOK`. -/
theorem levExp_all_append (a b : List Nat) :
    (a ++ b).all (fun e => decide (1 ≤ e))
      = (a.all (fun e => decide (1 ≤ e)) && b.all (fun e => decide (1 ≤ e))) :=
  List.all_append

end JSP773.TriD
