/-
Appendix D, §4.1 — the data layer for the two certificate families, and the link between
each family and `DChain`.

`DChain` says "if every link of the pair's chain is excluded, the pair is excluded".  This
file says what a link *is* for each family:

* **rank records** (`rank-intervals.json`, appendix D §4.1 proper): `recLink` turns a record
  into its link, and `recLink_covers_imp` shows the link's slope condition is literally
  `record_no_relation`'s `hρL`, `hρH`, `hedge`, so those obligations are discharged by
  `record_no_relation` and nothing else is needed.
* **small-length identities** (`small-identities.json`, manuscript §5): these are *not* rank
  certificates — §5 builds an explicit invariant differential and contradicts §1's pole-order
  bound directly, so it never produces a unique-least-slack relation and cannot go through
  `no_relation_peilin`.  `SRec` is the record, `SmallIdExcl` is the one statement the
  generalized triples machine has to supply, and `smallId_no_relation` is the wrapper
  `DChain` consumes.  A singleton record can only come from here: the rank route needs its
  left end strict or its `hedge`, so it can never cover a single slope.
-/
import JSP773.DRecord
import JSP773.DChain

namespace JSP773.DChain

open JSP773.Comp

open Polynomial Finset JSP773.DSec1

/-! ### The rank route -/

/-- A rank record's link: its slope interval, left end included unless `op`. -/
def recLink (R : Rec) : Link :=
  ⟨if R.op then .open_ else .closed, R.Ln, R.Ld, R.Hn, R.Hd⟩

/-- The link's slope condition **is** `record_no_relation`'s three slope hypotheses, in that
order.  So a rank link's obligation in `DChain` is closed by `record_no_relation` alone. -/
theorem recLink_covers_imp {R : Rec} {q p : Int} (h : (recLink R).covers q p) :
    (R.Ln : Int) * q ≤ p * R.Ld ∧ p * R.Hd < R.Hn * q ∧
      (R.op = true → (R.Ln : Int) * q ≠ p * R.Ld) := by
  cases hop : R.op
  · simp only [recLink, hop, Link.covers] at h
    exact ⟨h.1, h.2, by simp⟩
  · simp only [recLink, hop, Link.covers] at h
    exact ⟨h.1.le, h.2, fun _ => ne_of_lt h.1⟩

/-! ### The small-length route -/

/-- One row of a §5 identity: jet index `d`, exponents `a`, `b`, integer coefficient `c`. -/
structure SRow where
  d : Nat
  a : Nat
  b : Nat
  c : Int
deriving DecidableEq, Repr

/-- The header of a §5 record: everything except the row table.  Header `(k, l, w, o, x, y,
s, t0)`, the slope set `aN/aD .. bN/bD` with the right end never included and the left end
included unless `op` (`pt` means the set is the single slope `aN/aD`, in which case
`aN/aD = bN/bD` and `op` is false), and the least slacks `I`, `J` of the designated term.

The coverage layer needs only this; the row table is the certificate the §5 machine consumes,
and it is 18,240 rows with coefficients up to 1090 digits, so it is kept out of the chains.
The `(w, o)` pair indexes `small-jets.json`; the record file alone is not self-contained.

Census of the 144 records: 75 singletons, 41 left-open intervals, 28 left-closed intervals;
103 of them therefore carry a closed left end, read here from `op` and never from a
convention about how intervals are written. -/
structure SHead where
  k : Nat
  l : Nat
  w : Nat
  o : Nat
  x : Nat
  y : Nat
  s : Nat
  t0 : Nat
  aN : Int
  aD : Int
  bN : Int
  bD : Int
  op : Bool
  pt : Bool
  I : Int
  J : Int
deriving DecidableEq, Repr

/-- A full §5 record: its header and its row table. -/
structure SRec extends SHead where
  rows : List SRow
deriving Repr

/-- A §5 record's link.  The three kinds come from the two flags. -/
def srecLink (R : SHead) : Link :=
  ⟨if R.pt then .pt else if R.op then .open_ else .closed, R.aN, R.aD, R.bN, R.bD⟩

@[simp] theorem srecLink_kind_pt {R : SHead} (h : R.pt = true) : (srecLink R).kind = .pt := by
  simp [srecLink, h]

@[simp] theorem srecLink_kind_open {R : SHead} (hp : R.pt = false) (h : R.op = true) :
    (srecLink R).kind = .open_ := by simp [srecLink, hp, h]

@[simp] theorem srecLink_kind_closed {R : SHead} (hp : R.pt = false) (h : R.op = false) :
    (srecLink R).kind = .closed := by simp [srecLink, hp, h]

/-- What a singleton record covers, unpacked. -/
theorem srecLink_covers_pt {R : SHead} (h : R.pt = true) {q p : Int}
    (hc : (srecLink R).covers q p) : p * R.aD = R.aN * q := by
  simpa [Link.covers, srecLink, h] using hc

/-- What an interval record covers, unpacked: left end, then right end. -/
theorem srecLink_covers_iv {R : SHead} (h : R.pt = false) {q p : Int}
    (hc : (srecLink R).covers q p) :
    R.aN * q ≤ p * R.aD ∧ p * R.bD < R.bN * q ∧ (R.op = true → R.aN * q ≠ p * R.aD) := by
  cases hop : R.op
  · simp only [Link.covers, srecLink, h, hop, if_false, Bool.false_eq_true] at hc
    exact ⟨hc.1, hc.2, by simp⟩
  · simp only [Link.covers, srecLink, h, hop, if_true, if_false, Bool.false_eq_true] at hc
    exact ⟨hc.1.le, hc.2, fun _ => ne_of_lt hc.1⟩

set_option linter.unusedSectionVars false

section field

variable (𝕜 : Type*) [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **The one statement the generalized triples machine owes us.**  For a record `R` of
`small-identities.json` — only its header, since the row table is what the proof consumes and
not part of what is claimed — no `f, g` with the lone-mark property and slope in `R`'s slope
set exists.  The slope is `ρ = deg g / deg f`, written `(deg f, deg g)` in that order, and the
slope set is `R`'s link, so a singleton is a single slope and an interval excludes its right
end — exactly as `DChain` reads it.

Appendix C's `TriC*` is the `(k, l) = (3, 3)` case; parameterizing it over
`(k, l, w, o, x, y, s, t0)` is what makes this provable for all 144 records.  The 103 closed
left ends need the "tied classes vanish only in sum" route, the same one appendix C's two
middle endpoints needed, so that route has to be exposed by the parameterization rather than
left specific to `(3,3)`.

To prove it, case on `R.pt` and `R.op` and use `srecLink_covers_pt` / `srecLink_covers_iv`. -/
def SmallIdExcl (R : SHead) : Prop :=
  ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
    (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
    (srecLink R).covers f.natDegree g.natDegree →
    False

/-- A rank record's exclusion, in the shape `DChain` consumes: the slope condition is the
record's own link.  This is `record_no_relation` with its three slope hypotheses packaged. -/
def RankExcl (R : Rec) : Prop :=
  ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
    (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
    (recLink R).covers f.natDegree g.natDegree →
    False

variable {𝕜}

/-- `RankExcl` from the generated per-record theorem of a **left-open** record, which carries
`hedge`. -/
theorem rankExcl_of_open {R : Rec} (hop : R.op = true)
    (h : ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
      (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
              τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
            (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
              τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
      ((R.Ln : Int) * f.natDegree ≤ (g.natDegree : Int) * R.Ld) →
      ((g.natDegree : Int) * R.Hd < R.Hn * f.natDegree) →
      ((R.Ln : Int) * f.natDegree ≠ (g.natDegree : Int) * R.Ld) → False) :
    RankExcl 𝕜 R := by
  intro f g hf hg tstar hlone hcov
  obtain ⟨h1, h2, h3⟩ := recLink_covers_imp hcov
  exact h hf hg hlone h1 h2 (h3 hop)

/-- `RankExcl` from the generated per-record theorem of a **left-closed** record, which has no
`hedge` argument. -/
theorem rankExcl_of_closed {R : Rec}
    (h : ∀ {f g : 𝕜[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : 𝕜},
      (∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
              τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
            (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
              τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar) →
      ((R.Ln : Int) * f.natDegree ≤ (g.natDegree : Int) * R.Ld) →
      ((g.natDegree : Int) * R.Hd < R.Hn * f.natDegree) → False) :
    RankExcl 𝕜 R := by
  intro f g hf hg tstar hlone hcov
  obtain ⟨h1, h2, -⟩ := recLink_covers_imp hcov
  exact h hf hg hlone h1 h2

/-- The rank wrapper `DChain` consumes. -/
theorem rank_no_relation {R : Rec} (hR : RankExcl 𝕜 R)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar)
    (hcov : (recLink R).covers f.natDegree g.natDegree) : False :=
  hR hf hg hlone hcov

/-- The wrapper `DChain` consumes.  Same shape as `record_no_relation`, so §4.1 and every
`no_relation_peilin` call site stay exactly as they are: what changes is the list of links a
pair's chain is built from, not any existing declaration. -/
theorem smallId_no_relation {R : SHead} (hR : SmallIdExcl 𝕜 R)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg (R.k - 1)) f (R.k - 1 + 1) ∧
            τ ∉ marksP (pg (R.l - 1)) g (R.l - 1 + 1)) ∨
          (τ ∈ marksP (pg (R.l - 1)) g (R.l - 1 + 1) ∧
            τ ∉ marksP (pg (R.k - 1)) f (R.k - 1 + 1)) → τ = tstar)
    (hcov : (srecLink R).covers f.natDegree g.natDegree) : False :=
  hR hf hg hlone hcov

end field

end JSP773.DChain
