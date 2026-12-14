# Erdős 931 · JSP-000773

Private working tree for the Lean formalization. The full statement in
[JSP773/Statement.lean](JSP773/Statement.lean) is still conditional on the
equal-length case. The separate development for that case is excluded here.

The proof uses the approach of Peilin Liu and the finite data from
[the cited revision of the number theory notes](https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931).
The reduction through curves uses the OpenAI Lean library. The companion manuscript
gives the arguments and tracks differences in hypotheses and grids.

## Entry points

The final module is [DLinksClosed](JSP773/DLinksClosed.lean). All names in the
table are in the namespace `JSP773.DFiniteSlope`.

| Name | Target |
|---|---|
| `unequal_closed` | Both pole configurations are empty for every `3 ≤ ℓ < k`. |
| `erdos931_unequal` | Finiteness of `JSP773.Sol k ℓ` for those lengths. |
| `erdos931_of_equal` | The full conjecture given `∀ k : ℕ, 3 ≤ k → Both k k`. |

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

## Coverage data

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
return codes and transcripts. The [companion manuscript](https://github.com/dawncx0825/jsp-000773-erdos-931-manuscript)
is kept separately.
