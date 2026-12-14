import JSP773.TriC0

/-!
# Appendix C (k = ℓ = 3): the shape checks the *mathematics* needs (plan_C §1.2, §1.4)

`JSP773.TriC1.certWF` is the well-formedness the **checker** needs (it keeps the packed sort key
`grp * 1024 + u₂ * 32 + v₂` collision-free).  It is deliberately weak on the algebra: it only asks
`m.c.length ≤ j.u` and says nothing about the weight `Σc + Σd` or about `s, t₀, A, B`.

The maths of plan_C §1.4 needs more:

* **exact bidegree** `m.c.length = j.u`, `m.d.length = j.v` — the factor `r^{u} h^{v}` that
  `rowAgg` pulls out of a monomial is `r^{|c|} h^{|d|}`, so `|c|` must *be* `u`;
* **isobaric weight** `Σ m.c + Σ m.d = c.w` — this is what makes `x^w · B_k(F, G)` a product of the
  *finite* quantities `x^i F_i`, i.e. the whole reason `J` is a differential of weight `w`;
* **real labels** `1 ≤ i ≤ o` — `jet f 0` is not a jet;
* **positivity** `1 ≤ s, t₀, A, B` — plan_C §1.4 step 2 (`X, Y ≥ 1`) and §1.5 (the prefactor has a
  zero at a lone unmatched point).  The official script asserts `min(s,t,A,B) > 0`.

`certOK` is a decidable `Bool`, in a module free of `import Mathlib`, so that the certificate
replay (task T15) can discharge `certOK certLow = true` by `decide +kernel` next to the block
checks.  Nothing here is about the checker; `certWF` stays as it is.
-/

namespace JSP773.TriC2

open JSP773.TriC0

/-- One monomial of a `B_k`: exact bidegree, isobaric of weight `w`, labels in `[1, o]`. -/
def monoOK (c : Cert) (j : Jet) (m : Mono) : Bool :=
  (m.c.length == j.u) && (m.d.length == j.v) &&
    (m.c.sum + m.d.sum == c.w) &&
    m.c.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o)) &&
    m.d.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o))

/-- `B_k` is bihomogeneous of bidegree `(u, v)` and isobaric of weight `w`. -/
def jetOK (c : Cert) (j : Jet) : Bool := j.ms.all (monoOK c j)

/-- **The algebraic shape check.**  Positivity of the prefactor exponents, `w ≥ 3`, at least one
jet index, the row grouping aligned with the jet list, every `B_k` bihomogeneous and isobaric, and
the row exponents bounded by `w` (so that the level `X` stays in a finite range). -/
def certOK (c : Cert) : Bool :=
  decide (1 ≤ c.s) && decide (1 ≤ c.t0) && decide (1 ≤ c.A) && decide (1 ≤ c.B) &&
    decide (1 ≤ c.o) && decide (3 ≤ c.w) &&
    (c.rows.length == c.jets.length) &&
    c.jets.all (jetOK c) &&
    c.rows.all (fun rs => rs.all fun r => decide (r.a ≤ c.w) && decide (r.b ≤ c.w))

end JSP773.TriC2
