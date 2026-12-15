# Erdős 931 · JSP-000773

For fixed lengths k ≥ ℓ ≥ 3, there are only finitely many pairs of
disjoint blocks of consecutive positive integers, of lengths k and ℓ in
that order, whose products have the same prime divisors.

The complete theorem is [JSP773.erdos_931](JSP773/Solution.lean).
It has the same type as the main [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjectures/ErdosProblems/931.lean#L39-L42).
The products start at n₁ + 1 and n₂ + 1. The condition n₁ + k ≤ n₂
allows adjacent blocks. Neither of the two length cases is a hypothesis.

**Xiru An** ([@dawncx0825](https://github.com/dawncx0825)) directed the
formalization with substantial assistance from Claude and OpenAI Codex.
The proof uses Peilin Liu's strategy and finite data, with a different
reduction via the OpenAI Lean library and additional arguments for the
finite cases. See [sources and attribution](NOTICE.md) and the
[companion paper](https://github.com/dawncx0825/jsp-000773-erdos-931-paper).

## Entry points

All names in the table are in the namespace `JSP773`.

| Theorem | Conclusion |
|---|---|
| [`erdos_931`](JSP773/Solution.lean) | The statement with all quantifiers displayed. |
| [`erdos931_of_halves`](JSP773/Solution.lean) | [`Erdos931Statement`](JSP773/Statement.lean) with both cases discharged. |
| [`coreExclusion`](JSP773/Solution.lean) | Both pole configurations are impossible at all required lengths. |
| [`equalLengths_isEmpty`](JSP773/Solution.lean) | The diagonal for k ≥ 3. |
| [`DFiniteSlope.unequal_closed`](JSP773/DLinksClosed.lean) | The two pole configurations for 3 ≤ ℓ < k. |
| [`erdos931_from_cases`](JSP773/Final.lean) | The reduction taking a proof of each case. |

[PairReduction](JSP773/PairReduction.lean) applies the curve reduction at a
fixed pair. [Core](JSP773/Core.lean) and [Final](JSP773/Final.lean) also
retain the global reduction. The two halves use the same one-pole and
two-pole structures. In the corresponding slope checks, the order of the
first coordinate is `q` and the second is `p`, with slope `p/q`.

## Reproduction

Use Lean `leanprover/lean4:v4.34.1`, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` and openai/math
`0a7d702ba75db81ba09de7600adeefcd637588c1`. Install Git, elan, Bash, Python
3.11 or newer and NumPy. The generators were tested with NumPy 2.2.6.
The Python programs produce witnesses. Lean checks the witnesses and the
coverage proofs. Generated files occupy several gigabytes and the kernel
replays can require substantial CPU time and RAM. Keep the initial worker
count low on a shared machine.

Run from a clean checkout with the pinned Lean toolchain available.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install numpy==2.2.6
LEAN_NUM_THREADS=3 GENERATORS=2 bash scripts/replay.sh
```

The wrapper fetches the 747 imported OpenAI modules, downloads the Mathlib
cache, emits the rank and interval data, checks the inventory, runs
`lake build` and records each return code in `.lake/replay/*.rc`.
The full signatures and axiom reports are in `.lake/replay/check.log`.
To repeat the proof checks after generation, run

```sh
lake build
python3 scripts/check.py > .lake/Audit.lean
lake env lean -DautoImplicit=false .lake/Audit.lean > .lake/check.log
python3 scripts/check.py .lake/check.log
```

The expected axiom list at the theorem interfaces is
`[propext, Classical.choice, Quot.sound]`. Small arithmetic replays may be
axiom-free. The unlimited heartbeat setting occurs only in generated
Appendix D §4.1 files. No compiler-based decision procedure is used.

## Equal lengths

[Triples](JSP773/Triples.lean) treats k = 3. The three slope regions
are (1, 5/4), [5/4, 4/3] and (4/3, 3/2). Both boundary slopes are
handled in [TriC8Ends](JSP773/TriC8Ends.lean). The marked-point
checks meet in [TriC7Owed](JSP773/TriC7Owed.lean). The low table
contains seven blocks that are evaluated in six pieces each.
[TriFilter](JSP773/TriFilter.lean) proves filtering before aggregation
preserves the coefficient under test. [TriLowSplit](JSP773/TriLowSplit.lean)
proves the intervals cover all relevant codes. The literal tables are
checked against the original in Lean and reproduced by
`scripts/diagonal/group.py`.

[EqualLengths](JSP773/EqualLengths.lean) treats k ≥ 4. The tables for
4, 5 and 6 are checked by [EqBLow](JSP773/EqBLow.lean), including
64 partial checks assembled in [EqBData4](JSP773/Cert/EqBData4.lean).
For k ≥ 7 the construction uses [EqBCols](JSP773/EqBCols.lean).

## Unequal lengths

The two disjoint sets of unequal lengths in the finite dispatch are tracked separately.

* [audit/cells.csv](audit/cells.csv) is a snapshot **before** replay of the
  explicit finite exceptions. Its 13,259 rows partition into 2,926 band
  cases, 5,153 high off-diagonal cases, 30 local rank cases, 1,255 strict
  cubic cases, 925 tail cases, 645 rank-only cases and 2,325 remaining
  short-list cases. The last two categories have `closed=0` in that input
  snapshot. Their proofs feed `DRanksClosed` and `DFiniteClosed`.
* [audit/pending.csv](audit/pending.csv) contains 3,048 cubic, 31 quartic
  and 2,396 rank witnesses. It is a generator input. The checker in
  [DShortReplay](JSP773/DShortReplay.lean) proves the finite list complete
  below the denominator threshold. [DDeltaCut](JSP773/DDeltaCut.lean)
  keeps the inequality strict. [audit/equality.csv](audit/equality.csv)
  records the 77 equality cases before the tail cut.
* The other 410 pairs use 1,624 rank intervals and 144 differential
  identities. [DTwoLinks](JSP773/DTwoLinks.lean) handles the slope endpoints
  and pole constraints. [DRecordTwo](JSP773/DRecordTwo.lean) provides the
  second pole argument for packed certificates. The final rank record
  is split across the tracked `R1623` files. [TriReal](JSP773/TriReal.lean)
  combines the two-sided marked-point check with the nonvanishing and
  grid arguments. Records 26 and 121 are in that module, the other 142
  in `TriAll48` and `TriAll96`.

## Verification records

The two audit scripts have separate roles.

* `scripts/check.py` requests the signature and axiom report for each
  theorem used at the proof interfaces. It requires exactly
  `[propext, Classical.choice, Quot.sound]` for each listed theorem.
* `scripts/certificates.py` checks the auxiliary arithmetic witnesses,
  including the rank and interval data. These can depend on a subset
  of the three standard axioms. Two private rank data assemblies are
  printed in the build log as well.

The source check in `scripts/audit.py` invokes `scripts/counts.py`
to reconstruct the finite range and enumerate the small denominators
in the order `(k, ℓ, q, p)`. Among 566,535 admissible quadruples,
560,037 pass the strict cubic test. The remaining 6,498 partition into
991 handled by the sharper tails, 32 local rank witnesses and 5,475
records in `audit/pending.csv`. All 77 exact equalities stay in the
remainder of the strict test. The audit also checks SHA-256 digests
of the tracked source, all regenerated intervals and all regenerated
rank files. The top-level mathematical theorems have no hypothesis
about the result of any Python program.

To regenerate the checked expansion tables for the largest marked-point
calculations, run `python3 scripts/marks/expand.py`. The tables are
included in Git and the Lean kernel checks their equality to the expansions.

See the [verification record](verification/README.md) for the commands,
return codes and transcripts. Some comments in intermediate modules
describe the state when those modules were written. The final assembly
and verification record give the scope of the submitted proof.
