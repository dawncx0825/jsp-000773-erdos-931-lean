/-
Appendix D, §4.1 — the coverage layer.

Each certificate (a rank record of `rank-intervals.json`, or a small-length identity of
`small-identities.json`) excludes one *set of slopes* for one length pair `(k, l)`:
a single slope, a left-closed interval, or a left-open interval; the right end is never
included.  §4.1's conclusion is about length *pairs*, so between the per-record theorems
and §4.1 there has to be a layer saying: for this pair, the records tile the whole
admissible slope range.  This file is that layer.

A *chain* is the records of one pair, sorted, each starting exactly where the previous one
stopped.  `ChainOK` checks that by integer comparison only — no rational arithmetic — and
`pair_excluded` turns "every link's slope set is excluded" into "no admissible slope
survives", which is what §4.1 consumes.

Two traps, both load-bearing, both read record by record and never by convention:
* a record's left end may be **closed** — e.g. `(4,3,3,2)` sits on the closed left end of
  `[3/2, 5/3)` — so `Kind` keeps `closed` and `open_` apart and `ChainOK` demands the
  position's strictness flag match the link that consumes it;
* a singleton record covers its point and nothing else, so it leaves the position
  *strictly* past that point, which is exactly what a following left-open link needs.
-/
import Mathlib.Tactic.Linarith

namespace JSP773.DChain

/-- What one certificate covers: a single slope, a left-closed interval, or a left-open
interval.  The right end is never included. -/
inductive Kind where
  | pt
  | closed
  | open_
deriving DecidableEq, Repr

/-- One link of a chain: its kind and the two endpoints as fractions `aN/aD`, `bN/bD`.
For `pt` only `aN/aD` is used. -/
structure Link where
  kind : Kind
  aN : Int
  aD : Int
  bN : Int
  bD : Int
deriving DecidableEq, Repr

/-- The slopes a link covers.  **The slope is `ρ = p / q`**, with `q` first: `aN/aD ≤ p/q`
is `aN * q ≤ p * aD` for positive `q, aD`, so no division appears.  Getting the two
arguments the wrong way round states the theorem about `1/ρ` and nothing complains, so
every caller passes `(q, p)` in that order. -/
def Link.covers (L : Link) (q p : Int) : Prop :=
  match L.kind with
  | .pt     => p * L.aD = L.aN * q
  | .closed => L.aN * q ≤ p * L.aD ∧ p * L.bD < L.bN * q
  | .open_  => L.aN * q < p * L.aD ∧ p * L.bD < L.bN * q

instance (L : Link) (q p : Int) : Decidable (L.covers q p) := by
  unfold Link.covers
  split <;> infer_instance

/-- Whether a link's left end has to be reached with the slope already known to be
*strictly* past the position. -/
def needStrict : Kind → Bool
  | .pt     => false
  | .closed => false
  | .open_  => true

/-- A position in the chain: a fraction `N/D` and whether the slope is already known to be
strictly past it. -/
abbrev Pos := Int × Int × Bool

/-- Where a link leaves the walk.  A singleton consumes its own point, so it leaves the
position strict; an interval stops at its right end, which it does not cover. -/
def Link.next (L : Link) : Pos :=
  match L.kind with
  | .pt => (L.aN, L.aD, true)
  | _   => (L.bN, L.bD, false)

/-- `ChainOK c ch` : the links of `ch` start at `c` and each starts exactly where the
previous stopped, with matching strictness.  Decidable by `decide`. -/
def ChainOK : Pos → List Link → Bool
  | _, [] => true
  | c, L :: ls =>
      (L.aN == c.1 && L.aD == c.2.1 && (c.2.2 == needStrict L.kind)) && ChainOK L.next ls

/-- Where the chain ends. -/
def finish : Pos → List Link → Pos
  | c, [] => c
  | _, L :: ls => finish L.next ls

/-- The slope `ρ = p/q` is at or past the position (strictly past, if the flag says so). -/
def Pos.below : Pos → Int → Int → Prop
  | (aN, aD, true), q, p => aN * q < p * aD
  | (aN, aD, false), q, p => aN * q ≤ p * aD

@[simp] theorem below_true {aN aD q p : Int} :
    Pos.below (aN, aD, true) q p = (aN * q < p * aD) := rfl

@[simp] theorem below_false {aN aD q p : Int} :
    Pos.below (aN, aD, false) q p = (aN * q ≤ p * aD) := rfl

/-- A slope inside a well-formed chain's span is covered by one of its links. -/
theorem chain_covers {q p : Int} : ∀ (c : Pos) (ch : List Link),
    ChainOK c ch = true → c.below q p →
    p * (finish c ch).2.1 < (finish c ch).1 * q → ∃ L ∈ ch, L.covers q p := by
  intro c ch
  induction ch generalizing c with
  | nil =>
    obtain ⟨cN, cD, cS⟩ := c
    intro _ hlo hhi
    cases cS <;> simp only [finish, below_true, below_false] at hlo hhi <;> omega
  | cons L ls ih =>
    obtain ⟨cN, cD, cS⟩ := c
    intro hok hlo hhi
    simp only [ChainOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨ha1, ha2⟩, hstr⟩, htl⟩ := hok
    simp only [finish] at hhi
    subst ha1; subst ha2; subst hstr
    cases hk : L.kind with
    | pt =>
      simp only [hk, needStrict, below_false] at hlo
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact ⟨L, List.mem_cons_self .., by simp only [Link.covers, hk]; omega⟩
      · obtain ⟨L', hL', hc⟩ := ih L.next htl
          (by simp only [Link.next, hk, below_true]; exact hlt)
          (by simpa only [Link.next, hk] using hhi)
        exact ⟨L', List.mem_cons_of_mem _ hL', hc⟩
    | closed =>
      simp only [hk, needStrict, below_false] at hlo
      by_cases hb : p * L.bD < L.bN * q
      · exact ⟨L, List.mem_cons_self .., by simp only [Link.covers, hk]; exact ⟨hlo, hb⟩⟩
      · obtain ⟨L', hL', hc⟩ := ih L.next htl
          (by simp only [Link.next, hk, below_false]; omega)
          (by simpa only [Link.next, hk] using hhi)
        exact ⟨L', List.mem_cons_of_mem _ hL', hc⟩
    | open_ =>
      simp only [hk, needStrict, below_true] at hlo
      by_cases hb : p * L.bD < L.bN * q
      · exact ⟨L, List.mem_cons_self .., by simp only [Link.covers, hk]; exact ⟨hlo, hb⟩⟩
      · obtain ⟨L', hL', hc⟩ := ih L.next htl
          (by simp only [Link.next, hk, below_false]; omega)
          (by simpa only [Link.next, hk] using hhi)
        exact ⟨L', List.mem_cons_of_mem _ hL', hc⟩

/-- **The exit used per length pair.**  `hok` and the two endpoint facts are `decide`d from
the generated chain; `hlink` is the list of per-record theorems. -/
theorem pair_excluded {q p : Int} {c : Pos} {ch : List Link}
    (hok : ChainOK c ch = true) (hlo : c.below q p)
    (hhi : p * (finish c ch).2.1 < (finish c ch).1 * q)
    (hlink : ∀ L ∈ ch, L.covers q p → False) : False := by
  obtain ⟨L, hL, hc⟩ := chain_covers c ch hok hlo hhi
  exact hlink L hL hc

end JSP773.DChain
