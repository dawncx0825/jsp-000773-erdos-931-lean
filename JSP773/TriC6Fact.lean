import JSP773.TriC2Jet
import JSP773.TriC6Core

/-!
# Appendix C (k = ℓ = 3): the leading coefficient at infinity (task T12, part 1)

`JSP773.RF` (`EqBRatFunc.lean`) has the *orders* at infinity — `ordInf`, `InfGE` — but not the
leading coefficient.  This file adds the missing layer and the two Appendix C inputs that need it.

* `LeadInf d a h` : `h = a·t^d + (lower order)`, i.e. `RF.InfGE (1 − d) (h − C a·X^d)`.  Closed
  under `+` (same `d`), adding a lower-order term, `*`, `^`, `C ·`, `⁻¹`, `/`, and `RF.deriv`
  (`d ↦ d − 1`, `a ↦ d·a`); `LeadInf.ne_zero` is the reason the whole computation is done.
  `exists_leadInf` says every nonzero rational function has one, so no `λ`, `μ` has to be
  hypothesised by the consumers.
* `ell_leadInf` : `ℓ_f = 2mλ^{−2} t^{−2m−1} + …` at a pole of order `m` at infinity (plan_C §1.6).
* `jet_leadInf` : `F_i = −λ^{−2}(−2m)_i/(i−1)! · t^{−2m−i} + …`, the *falling factorial* form of
  plan_C §1.6, second bullet (the paper's `ξ = log t` route gives `(−2m)^i` instead).
* `descJet_sound` : soundness of the `JSP773.TriC6.descOK` check of `TriC6Core` — the per-`B_k`
  falling-factorial identity of plan_C §1.6 bullet 2 / §3.2 item 6, which is what turns the
  `(−2m)_ν` of `jet_leadInf` back into the `m^{Σc} n^{Σd}` of `JSP773.TriC3.classPoly`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC6

open Polynomial JSP773.TriC0 JSP773.TriC3

/-! ## Falling factorials -/

section FF

variable {R : Type*} [CommRing R]

/-- `(x)_n = x(x−1)⋯(x−n+1)`. -/
def ffR (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => (x - (n : R)) * ffR x n

/-- `∏_{ν ∈ l} (x)_ν`. -/
def ffProd (x : R) : List ℕ → R
  | [] => 1
  | i :: l => ffR x i * ffProd x l

@[simp] lemma ffR_zero (x : R) : ffR x 0 = 1 := rfl

lemma ffR_succ (x : R) (n : ℕ) : ffR x (n + 1) = (x - (n : R)) * ffR x n := rfl

@[simp] lemma ffProd_nil (x : R) : ffProd x ([] : List ℕ) = 1 := rfl

lemma ffProd_cons (x : R) (i : ℕ) (l : List ℕ) :
    ffProd x (i :: l) = ffR x i * ffProd x l := rfl

lemma ffProd_append (x : R) : ∀ (l l' : List ℕ),
    ffProd x (l ++ l') = ffProd x l * ffProd x l'
  | [], l' => by simp [ffProd]
  | i :: l, l' => by
    rw [List.cons_append, ffProd_cons, ffProd_cons, ffProd_append x l l', mul_assoc]

/-- Peeling the *first* factor instead of the last: `(x)_{n+1} = x·(x−1)_n`. -/
lemma ffR_succ_left (x : R) : ∀ n : ℕ, ffR x (n + 1) = x * ffR (x - 1) n
  | 0 => by simp [ffR]
  | n + 1 => by
    rw [ffR_succ x (n + 1), ffR_succ_left x n, ffR_succ (x - 1) n]
    push_cast
    ring

end FF

/-! ## Evaluation of the checker's coefficient tables -/

section Eval

variable {R : Type*} [CommRing R]

/-- A univariate coefficient list, evaluated (index = power). -/
def eval1 : List Int → R → R
  | [], _ => 0
  | a :: p, x => (a : R) + x * eval1 p x

/-- A bivariate coefficient table, evaluated: outer index = power of `x`, inner = power of `y`. -/
def eval2 : List (List Int) → R → R → R
  | [], _, _ => 0
  | p :: P, x, y => eval1 p y + x * eval2 P x y

@[simp] lemma eval1_nil (x : R) : eval1 ([] : List Int) x = 0 := rfl

@[simp] lemma eval1_cons (a : Int) (p : List Int) (x : R) :
    eval1 (a :: p) x = (a : R) + x * eval1 p x := rfl

@[simp] lemma eval2_nil (x y : R) : eval2 ([] : List (List Int)) x y = 0 := rfl

@[simp] lemma eval2_cons (p : List Int) (P : List (List Int)) (x y : R) :
    eval2 (p :: P) x y = eval1 p y + x * eval2 P x y := rfl

lemma eval1_addU : ∀ (p q : List Int) (x : R),
    eval1 (addU p q) x = eval1 p x + eval1 q x
  | [], q, x => by rw [addU]; simp
  | a :: p, [], x => by
      rw [addU]
      · simp
      · simp
  | a :: p, b :: q, x => by
    rw [addU, eval1_cons, eval1_cons, eval1_cons, eval1_addU p q x]
    push_cast
    ring

lemma eval1_scaleU (k : Int) : ∀ (p : List Int) (x : R),
    eval1 (scaleU k p) x = (k : R) * eval1 p x
  | [], x => by rw [scaleU]; simp
  | a :: p, x => by
    rw [scaleU, eval1_cons, eval1_cons, eval1_scaleU k p x]
    push_cast
    ring

lemma eval1_mulU : ∀ (p q : List Int) (x : R),
    eval1 (mulU p q) x = eval1 p x * eval1 q x
  | [], q, x => by rw [mulU]; simp
  | a :: p, q, x => by
    rw [mulU, eval1_addU, eval1_scaleU, eval1_cons, eval1_mulU p q x, eval1_cons]
    push_cast
    ring

lemma eval1_zerosU : ∀ (n : ℕ) (x : R), eval1 (zerosU n) x = 0
  | 0, x => by rw [zerosU]; simp
  | n + 1, x => by rw [zerosU, eval1_cons, eval1_zerosU n x]; simp

lemma eval1_monoU : ∀ (j : ℕ) (k : Int) (x : R), eval1 (monoU j k) x = (k : R) * x ^ j
  | 0, k, x => by rw [monoU, zerosU]; simp
  | j + 1, k, x => by
    rw [monoU, zerosU, List.cons_append, eval1_cons]
    rw [show (zerosU j ++ [k] : List Int) = monoU j k from rfl, eval1_monoU j k x]
    push_cast
    ring

lemma eval1_dfU : ∀ (n : ℕ) (x : R), eval1 (dfU n) x = ffR x n
  | 0, x => by rw [dfU]; simp [ffR]
  | n + 1, x => by
    rw [dfU, eval1_mulU, eval1_dfU n x, ffR_succ]
    simp only [eval1_cons, eval1_nil]
    push_cast
    ring

lemma eval1_ffU : ∀ (l : List ℕ) (x : R), eval1 (ffU l) x = ffProd x l
  | [], x => by rw [ffU]; simp [ffProd]
  | i :: l, x => by rw [ffU, eval1_mulU, eval1_dfU, eval1_ffU l x, ffProd_cons]

lemma eval2_addP : ∀ (P Q : List (List Int)) (x y : R),
    eval2 (addP P Q) x y = eval2 P x y + eval2 Q x y
  | [], Q, x, y => by rw [addP]; simp
  | p :: P, [], x, y => by
      rw [addP]
      · simp
      · simp
  | p :: P, q :: Q, x, y => by
    rw [addP, eval2_cons, eval2_cons, eval2_cons, eval1_addU, eval2_addP P Q x y]
    ring

lemma eval2_outerP : ∀ (a b : List Int) (x y : R),
    eval2 (outerP a b) x y = eval1 a x * eval1 b y
  | [], b, x, y => by rw [outerP]; simp
  | a :: p, b, x, y => by
    rw [outerP, List.map_cons, eval2_cons, eval1_scaleU, eval1_cons,
      show (p.map (fun z => scaleU z b)) = outerP p b from rfl, eval2_outerP p b x y]
    ring

lemma eval2_shiftP : ∀ (n : ℕ) (P : List (List Int)) (x y : R),
    eval2 (shiftP n P) x y = x ^ n * eval2 P x y
  | 0, P, x, y => by rw [shiftP]; simp
  | n + 1, P, x, y => by
    rw [shiftP, eval2_cons, eval2_shiftP n P x y, eval1_nil]
    ring

lemma eval2_monoP (i j : ℕ) (k : Int) (x y : R) :
    eval2 (monoP i j k) x y = (k : R) * x ^ i * y ^ j := by
  rw [monoP, eval2_shiftP, eval2_cons, eval2_nil, eval1_monoU]
  ring

lemma eval1_of_isZeroU : ∀ {p : List Int}, isZeroU p = true → ∀ x : R, eval1 p x = 0
  | [], _, x => by simp
  | a :: p, h, x => by
    rw [isZeroU, List.all_cons, Bool.and_eq_true] at h
    have ha : a = 0 := by simpa using h.1
    have := eval1_of_isZeroU (p := p) (by rw [isZeroU]; exact h.2) x
    rw [eval1_cons, ha, this]
    simp

lemma eval2_of_isZeroP : ∀ {P : List (List Int)}, isZeroP P = true → ∀ x y : R, eval2 P x y = 0
  | [], _, x, y => by simp
  | p :: P, h, x, y => by
    rw [isZeroP, List.all_cons, Bool.and_eq_true] at h
    have := eval2_of_isZeroP (P := P) (by rw [isZeroP]; exact h.2) x y
    rw [eval2_cons, eval1_of_isZeroU h.1, this]
    simp

end Eval

/-! ## Soundness of the falling-factorial check (plan_C §1.6 bullet 2, §3.2 item 6) -/

section Desc

variable {R : Type*} [CommRing R]

lemma eval2_descMono (fw : ℕ) (m : Mono) (x y : R) :
    eval2 (descMono fw m) x y
      = (kappa fw m : R) * (ffProd x m.c * ffProd y m.d - x ^ natSum m.c * y ^ natSum m.d) := by
  rw [descMono, eval2_addP, eval2_outerP, eval2_monoP, eval1_scaleU, eval1_ffU, eval1_ffU]
  push_cast
  ring

lemma eval2_descJet (fw : ℕ) : ∀ (ms : List Mono) (x y : R),
    eval2 (descJet fw ms) x y
      = (ms.map (fun m => (kappa fw m : R)
          * (ffProd x m.c * ffProd y m.d - x ^ natSum m.c * y ^ natSum m.d))).sum
  | [], x, y => by rw [descJet]; simp
  | m :: ms, x, y => by
    rw [descJet, eval2_addP, eval2_descMono, eval2_descJet fw ms x y, List.map_cons,
      List.sum_cons]

private lemma sum_map_sub {α : Type*} (a b : α → R) : ∀ l : List α,
    (l.map (fun t => a t - b t)).sum = (l.map a).sum - (l.map b).sum
  | [] => by simp
  | t :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_sub a b l, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    ring

/-- **Soundness of the falling-factorial check** (plan_C §1.6, second bullet; §3.2 item 6).
If `descJetOK w jt` holds then, in every commutative ring and at every pair of arguments,

  `Σ_{(c,d,z) ∈ B_k} z (w!/∏(ν−1)!) ∏_{ν∈c}(x)_ν ∏_{ν∈d}(y)_ν`
    `= Σ_{(c,d,z) ∈ B_k} z (w!/∏(ν−1)!) x^{Σc} y^{Σd}`.

Substituting `x = −2m`, `y = −2n` and using the isobaric weight `Σc + Σd = w` is what connects
`jet_leadInf` to `JSP773.TriC3.classPoly` — see `JSP773.TriC6.monoDesc_eq` in `TriC6Lead`. -/
theorem descJet_sound {w : ℕ} {jt : Jet} (h : descJetOK w jt = true) (x y : R) :
    (jt.ms.map (fun m => (kappa (facN w) m : R) * (ffProd x m.c * ffProd y m.d))).sum
      = (jt.ms.map (fun m => (kappa (facN w) m : R) * (x ^ natSum m.c * y ^ natSum m.d))).sum := by
  have hz : eval2 (descJet (facN w) jt.ms) x y = (0 : R) :=
    eval2_of_isZeroP (by rw [descJetOK] at h; exact h) x y
  rw [eval2_descJet] at hz
  have hsplit : ((jt.ms.map (fun m => (kappa (facN w) m : R)
        * (ffProd x m.c * ffProd y m.d - x ^ natSum m.c * y ^ natSum m.d))).sum)
      = (jt.ms.map (fun m => (kappa (facN w) m : R) * (ffProd x m.c * ffProd y m.d))).sum
        - (jt.ms.map (fun m => (kappa (facN w) m : R) * (x ^ natSum m.c * y ^ natSum m.d))).sum := by
    rw [← sum_map_sub]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    ring
  rw [hsplit] at hz
  exact sub_eq_zero.mp hz

end Desc

/-! ## The leading coefficient at infinity -/

variable {𝕜 : Type*} [Field 𝕜]

private lemma X_ne_zero : (RatFunc.X : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h2 := congrArg RF.ordInf h
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    RF.ordInf_ofPoly, Polynomial.natDegree_X] at h2
  unfold RF.ordInf RatFunc.intDegree at h2
  simp [RatFunc.num_zero, RatFunc.denom_zero] at h2

private lemma ordInf_X : RF.ordInf (RatFunc.X : RatFunc 𝕜) = -1 := by
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    RF.ordInf_ofPoly, Polynomial.natDegree_X]
  norm_num

private lemma ordInf_C' (a : 𝕜) : RF.ordInf (RatFunc.C a : RatFunc 𝕜) = 0 := by
  rw [show (RatFunc.C a : RatFunc 𝕜) = RF.ofPoly (Polynomial.C a) from
    (RatFunc.algebraMap_C a).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
  simp

private lemma C_ne_zero' {a : 𝕜} (ha : a ≠ 0) : (RatFunc.C a : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C a : RatFunc 𝕜) = RF.ofPoly (Polynomial.C a) from
    (RatFunc.algebraMap_C a).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 ha)

private lemma ordInf_zpow' {h : RatFunc 𝕜} (hh : h ≠ 0) (d : ℤ) :
    RF.ordInf (h ^ d) = d * RF.ordInf h := by
  obtain ⟨k, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [zpow_natCast, RF.ordInf_pow]
  · rw [zpow_neg, zpow_natCast, RF.ordInf_inv, RF.ordInf_pow]
    ring

private lemma Xzpow_ne_zero (d : ℤ) : ((RatFunc.X : RatFunc 𝕜) ^ d) ≠ 0 :=
  zpow_ne_zero d X_ne_zero

private lemma ordInf_Xzpow (d : ℤ) : RF.ordInf ((RatFunc.X : RatFunc 𝕜) ^ d) = -d := by
  rw [ordInf_zpow' X_ne_zero, ordInf_X]
  ring

/-- `a·t^d`, the leading monomial. -/
private def mon (d : ℤ) (a : 𝕜) : RatFunc 𝕜 := RatFunc.C a * (RatFunc.X : RatFunc 𝕜) ^ d

private lemma mon_ne_zero {d : ℤ} {a : 𝕜} (ha : a ≠ 0) : mon d a ≠ 0 :=
  mul_ne_zero (C_ne_zero' ha) (Xzpow_ne_zero d)

private lemma ordInf_mon {d : ℤ} {a : 𝕜} (ha : a ≠ 0) : RF.ordInf (mon d a) = -d := by
  rw [mon, RF.ordInf_mul (C_ne_zero' ha) (Xzpow_ne_zero d), ordInf_C', ordInf_Xzpow, zero_add]

private lemma infGE_mon (d : ℤ) (a : 𝕜) : RF.InfGE (-d) (mon d a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl (by simp [mon])
  · exact Or.inr (le_of_eq (ordInf_mon ha).symm)

private lemma mon_mul (d e : ℤ) (a b : 𝕜) : mon d a * mon e b = mon (d + e) (a * b) := by
  rw [mon, mon, mon, map_mul, zpow_add₀ X_ne_zero]
  ring

private lemma mon_zero (d : ℤ) : mon d (0 : 𝕜) = 0 := by simp [mon]

private lemma mon_add (d : ℤ) (a b : 𝕜) : mon d a + mon d b = mon d (a + b) := by
  rw [mon, mon, mon, map_add]
  ring

/-- **`h = a·t^d + (lower order)`**: the leading-coefficient layer on top of `RF.InfGE`.
`a = 0` is allowed and then just says that the degree of `h` is below `d`. -/
def LeadInf (d : ℤ) (a : 𝕜) (h : RatFunc 𝕜) : Prop := RF.InfGE (1 - d) (h - mon d a)

lemma leadInf_iff (d : ℤ) (a : 𝕜) (h : RatFunc 𝕜) :
    LeadInf d a h ↔ RF.InfGE (1 - d) (h - RatFunc.C a * (RatFunc.X : RatFunc 𝕜) ^ d) := Iff.rfl

theorem LeadInf.infGE {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    RF.InfGE (-d) h := by
  have h1 : RF.InfGE (-d) (h - mon d a) := RF.InfGE.mono hl (by omega)
  have := h1.add (infGE_mon d a)
  rwa [sub_add_cancel] at this

theorem LeadInf.ne_zero {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (ha : a ≠ 0) :
    h ≠ 0 := by
  intro h0
  rw [LeadInf, h0, zero_sub] at hl
  rcases hl with hc | hc
  · exact mon_ne_zero ha (by linear_combination -hc)
  · rw [RF.ordInf_neg, ordInf_mon ha] at hc
    omega

theorem LeadInf.ordInf_eq {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (ha : a ≠ 0) :
    RF.ordInf h = -d := by
  rcases eq_or_ne (h - mon d a) 0 with h0 | h0
  · rw [show h = mon d a from by linear_combination h0, ordInf_mon ha]
  · have hord : 1 - d ≤ RF.ordInf (h - mon d a) := hl.resolve_left h0
    have hsum : (mon d a) + (h - mon d a) = h := by ring
    have hlt : RF.ordInf (mon d a) < RF.ordInf (h - mon d a) := by
      rw [ordInf_mon ha]; omega
    have hadd := RF.ordInf_add_eq_of_lt (mon_ne_zero ha) h0 hlt
    rw [hsum] at hadd
    rw [hadd.2, ordInf_mon ha]

/-- Adding something of strictly smaller degree does not change the leading coefficient. -/
theorem LeadInf.add_lower {d : ℤ} {a : 𝕜} {h k : RatFunc 𝕜} (hl : LeadInf d a h)
    (hk : RF.InfGE (1 - d) k) : LeadInf d a (h + k) := by
  rw [LeadInf, show h + k - mon d a = (h - mon d a) + k from by ring]
  exact RF.InfGE.add hl hk

theorem LeadInf.add {d : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf d b k) : LeadInf d (a + b) (h + k) := by
  rw [LeadInf, show h + k - mon d (a + b) = (h - mon d a) + (k - mon d b) from by
    rw [← mon_add]; ring]
  exact RF.InfGE.add hh hk

theorem LeadInf.neg {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    LeadInf d (-a) (-h) := by
  rw [LeadInf, show -h - mon d (-a) = -(h - mon d a) from by rw [mon, mon, map_neg]; ring]
  exact RF.InfGE.neg hl

theorem LeadInf.sub {d : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf d b k) : LeadInf d (a - b) (h - k) := by
  have := hh.add hk.neg
  rwa [show a + -b = a - b from by ring, show h + -k = h - k from by ring] at this

theorem LeadInf.C_mul {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (c : 𝕜) :
    LeadInf d (c * a) (RatFunc.C c * h) := by
  have h0 : RF.InfGE 0 (RatFunc.C c : RatFunc 𝕜) := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (by simp)
    · exact Or.inr (le_of_eq (ordInf_C' c).symm)
  have hmul := h0.mul hl
  rw [zero_add] at hmul
  rw [LeadInf, show RatFunc.C c * h - mon d (c * a) = RatFunc.C c * (h - mon d a) from by
    rw [mon, mon, map_mul]; ring]
  exact hmul

theorem LeadInf.mul {d e : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf e b k) : LeadInf (d + e) (a * b) (h * k) := by
  have key : h * k - mon (d + e) (a * b)
      = (h - mon d a) * k + mon d a * (k - mon e b) := by
    rw [← mon_mul]; ring
  rw [LeadInf, key]
  have h1 : RF.InfGE (1 - d + -e) ((h - mon d a) * k) := RF.InfGE.mul hh hk.infGE
  have h2 : RF.InfGE (-d + (1 - e)) (mon d a * (k - mon e b)) := RF.InfGE.mul (infGE_mon d a) hk
  exact RF.InfGE.add (RF.InfGE.mono h1 (by omega)) (RF.InfGE.mono h2 (by omega))

theorem LeadInf.pow {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    ∀ n : ℕ, LeadInf ((n : ℤ) * d) (a ^ n) (h ^ n)
  | 0 => by
      rw [LeadInf, show ((0 : ℕ) : ℤ) * d = 0 from by push_cast; ring]
      refine Or.inl ?_
      rw [mon, pow_zero, pow_zero, zpow_zero, map_one]
      ring
  | n + 1 => by
      have := (hl.pow n).mul hl
      rwa [show ((n : ℤ) * d + d) = (((n + 1 : ℕ) : ℤ) * d) from by push_cast; ring,
        show a ^ n * a = a ^ (n + 1) from (pow_succ a n).symm,
        show h ^ n * h = h ^ (n + 1) from (pow_succ h n).symm] at this

theorem LeadInf.inv {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (ha : a ≠ 0) :
    LeadInf (-d) a⁻¹ h⁻¹ := by
  have hhne : h ≠ 0 := hl.ne_zero ha
  have hmne : mon d a ≠ 0 := mon_ne_zero ha
  have hminv : mon (-d) a⁻¹ = (mon d a)⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [mon_mul, show d + -d = 0 from by ring, mul_inv_cancel₀ ha, mon, zpow_zero, map_one, mul_one]
  have key : h⁻¹ - mon (-d) a⁻¹ = (mon d a - h) * (h * mon d a)⁻¹ := by
    rw [hminv, mul_inv, sub_mul]
    field_simp
  rw [LeadInf, key]
  have h1 : RF.InfGE (1 - d) (mon d a - h) := by
    have := RF.InfGE.neg hl
    rwa [show -(h - mon d a) = mon d a - h from by ring] at this
  have h2 : RF.InfGE (2 * d) ((h * mon d a)⁻¹) := by
    refine Or.inr ?_
    rw [RF.ordInf_inv, RF.ordInf_mul hhne hmne, hl.ordInf_eq ha, ordInf_mon ha]
    omega
  exact RF.InfGE.mono (RF.InfGE.mul h1 h2) (by omega)

theorem LeadInf.div {d e : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf e b k) (hb : b ≠ 0) : LeadInf (d - e) (a / b) (h / k) := by
  have := hh.mul (hk.inv hb)
  rwa [show d + -e = d - e from by ring, show a * b⁻¹ = a / b from (div_eq_mul_inv a b).symm,
    show h * k⁻¹ = h / k from (div_eq_mul_inv h k).symm] at this

/-- Differentiation: the degree drops by one and the leading coefficient is multiplied by it. -/
theorem LeadInf.deriv {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    LeadInf (d - 1) ((d : 𝕜) * a) (RF.deriv h) := by
  have hmd : RF.deriv (mon d a) = mon (d - 1) ((d : 𝕜) * a) := by
    rw [mon, mon, RF.deriv_C_mul, RF.deriv_zpow _ X_ne_zero, RF.deriv_X, mul_one,
      show ((d : ℤ) : RatFunc 𝕜) = RatFunc.C ((d : ℤ) : 𝕜) from
        (map_intCast (RatFunc.C (K := 𝕜)) d).symm, map_mul]
    ring
  have hd := RF.InfGE.of_deriv hl
  rw [RF.deriv_sub, hmd] at hd
  exact RF.InfGE.mono hd (by omega)

theorem LeadInf.lower_add {d : ℤ} {a : 𝕜} {h k : RatFunc 𝕜} (hk : LeadInf d a k)
    (hh : RF.InfGE (1 - d) h) : LeadInf d a (h + k) := by
  have := hk.add_lower hh
  rwa [add_comm k h] at this

theorem leadInf_C (a : 𝕜) : LeadInf 0 a (RatFunc.C a) := by
  refine Or.inl ?_
  rw [mon, zpow_zero, mul_one]
  ring

theorem leadInf_intCast (z : ℤ) : LeadInf 0 ((z : ℤ) : 𝕜) ((z : ℤ) : RatFunc 𝕜) := by
  rw [← map_intCast (RatFunc.C (K := 𝕜)) z]
  exact leadInf_C _

/-- A term of strictly smaller degree, seen from the level `D`. -/
theorem LeadInf.lower {d D : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (hdD : d < D) :
    RF.InfGE (1 - D) h := RF.InfGE.mono hl.infGE (by omega)

theorem leadInf_zero (d : ℤ) : LeadInf d (0 : 𝕜) (0 : RatFunc 𝕜) := by
  refine Or.inl ?_
  rw [mon_zero]
  ring

theorem leadInf_of_infGE {d : ℤ} {h : RatFunc 𝕜} (hh : RF.InfGE (1 - d) h) :
    LeadInf d (0 : 𝕜) h := by
  rw [LeadInf, mon_zero, sub_zero]
  exact hh

theorem LeadInf.infGE_of_lt {d D : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h)
    (hdD : d ≤ D) : RF.InfGE (1 - D) (h - mon d a) := RF.InfGE.mono hl (by omega)

/-! ### Every nonzero rational function has a leading coefficient -/

lemma leadInf_ofPoly {p : 𝕜[X]} (hp : p ≠ 0) :
    LeadInf (p.natDegree : ℤ) p.leadingCoeff (RF.ofPoly p) := by
  have hmon : mon (p.natDegree : ℤ) p.leadingCoeff
      = RF.ofPoly (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) := by
    rw [mon, zpow_natCast,
      show RF.ofPoly (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree)
          = RF.ofPoly (Polynomial.C p.leadingCoeff) * RF.ofPoly (Polynomial.X ^ p.natDegree) from
        map_mul (algebraMap 𝕜[X] (RatFunc 𝕜)) _ _,
      show RF.ofPoly (Polynomial.X ^ p.natDegree : 𝕜[X])
          = (RatFunc.X : RatFunc 𝕜) ^ p.natDegree from by
        rw [show RF.ofPoly (Polynomial.X ^ p.natDegree : 𝕜[X])
            = (RF.ofPoly (Polynomial.X : 𝕜[X])) ^ p.natDegree from
          map_pow (algebraMap 𝕜[X] (RatFunc 𝕜)) _ _,
          show (RF.ofPoly (Polynomial.X : 𝕜[X])) = (RatFunc.X : RatFunc 𝕜) from
            RatFunc.algebraMap_X],
      show RF.ofPoly (Polynomial.C p.leadingCoeff) = RatFunc.C p.leadingCoeff from
        RatFunc.algebraMap_C _]
  have hsub : RF.ofPoly p - mon (p.natDegree : ℤ) p.leadingCoeff = RF.ofPoly p.eraseLead := by
    rw [hmon,
      show RF.ofPoly p - RF.ofPoly (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree)
          = RF.ofPoly (p - Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) from
        (map_sub (algebraMap 𝕜[X] (RatFunc 𝕜)) _ _).symm,
      Polynomial.self_sub_C_mul_X_pow]
  rw [LeadInf, hsub]
  rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p with hlt | h0
  · refine Or.inr ?_
    rw [RF.ordInf_ofPoly]
    omega
  · exact Or.inl (by rw [h0]; simp)

/-- **Every nonzero rational function has a leading coefficient at infinity.**  So the consumers of
this layer need not hypothesise `λ`, `μ`: `RF.ordInf f = -(m : ℤ)` is enough. -/
theorem exists_leadInf {h : RatFunc 𝕜} (hh : h ≠ 0) :
    ∃ a : 𝕜, a ≠ 0 ∧ LeadInf (-RF.ordInf h) a h := by
  have hnum : h.num ≠ 0 := RatFunc.num_ne_zero hh
  have hden : h.denom ≠ 0 := h.denom_ne_zero
  have hdiv := (leadInf_ofPoly hnum).div (leadInf_ofPoly hden)
    (Polynomial.leadingCoeff_ne_zero.2 hden)
  rw [show RF.ofPoly h.num / RF.ofPoly h.denom = h from RatFunc.num_div_denom h] at hdiv
  refine ⟨h.num.leadingCoeff / h.denom.leadingCoeff, div_ne_zero
    (Polynomial.leadingCoeff_ne_zero.2 hnum) (Polynomial.leadingCoeff_ne_zero.2 hden), ?_⟩
  rw [show -RF.ordInf h = (h.num.natDegree : ℤ) - (h.denom.natDegree : ℤ) from by
    unfold RF.ordInf RatFunc.intDegree; ring]
  exact hdiv

/-! ### List sums and products -/

lemma infGE_listSum {a : ℤ} : ∀ {L : List (RatFunc 𝕜)},
    (∀ x ∈ L, RF.InfGE a x) → RF.InfGE a L.sum
  | [], _ => Or.inl (by simp)
  | x :: L, h => by
    rw [List.sum_cons]
    exact (h x (by simp)).add (infGE_listSum fun y hy => h y (by simp [hy]))

lemma leadInf_listProd (b : ℕ → ℤ) (a : ℕ → 𝕜) (h : ℕ → RatFunc 𝕜) : ∀ (l : List ℕ),
    (∀ i ∈ l, LeadInf (b i) (a i) (h i)) →
      LeadInf ((l.map b).sum) ((l.map a).prod) ((l.map h).prod)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil, List.prod_nil]
      refine Or.inl ?_
      rw [mon, zpow_zero, map_one]
      ring
  | i :: l, hb => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (hb i (by simp)).mul (leadInf_listProd b a h l fun j hj => hb j (by simp [hj]))

/-- Pulling a constant factor out of a list product. -/
lemma prod_map_mul_const (a : ℕ → 𝕜) (t : 𝕜) : ∀ l : List ℕ,
    (l.map (fun i => a i * t)).prod = (l.map a).prod * t ^ l.length
  | [] => by simp
  | i :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_mul_const a t l, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    ring

/-! ## `ℓ_f` and its jets at a pole of order `m` at infinity (plan_C §1.6) -/

open JSP773.TriC2

/-- **The leading coefficient of `ℓ_f` at infinity**: `ℓ_f = 2mλ^{−2} t^{−2m−1} + …`
(plan_C §1.6). -/
theorem ell_leadInf {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m) (hlam : lam ≠ 0)
    (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-2 * (m : ℤ) - 1) (2 * (m : 𝕜) * (lam ^ 2)⁻¹) (ell f) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hf2 : LeadInf (2 * (m : ℤ)) (lam ^ 2) (f ^ 2) := by
    have := hf.pow 2
    rwa [show ((2 : ℕ) : ℤ) * (m : ℤ) = 2 * (m : ℤ) from by push_cast; ring] at this
  have hone : RF.InfGE (1 - 2 * (m : ℤ)) (-1 : RatFunc 𝕜) := by
    refine Or.inr ?_
    rw [RF.ordInf_neg, show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm,
      RF.ordInf_ofPoly]
    simp only [Polynomial.natDegree_one, Nat.cast_zero, neg_zero]
    omega
  have hw : LeadInf (2 * (m : ℤ)) (lam ^ 2) (f ^ 2 - 1) := by
    have := hf2.add_lower hone
    rwa [show f ^ 2 + (-1 : RatFunc 𝕜) = f ^ 2 - 1 from by ring] at this
  have hden : LeadInf (3 * (m : ℤ)) (lam ^ 3) (f * (f ^ 2 - 1)) := by
    have := hf.mul hw
    rwa [show (m : ℤ) + 2 * (m : ℤ) = 3 * (m : ℤ) from by ring,
      show lam * lam ^ 2 = lam ^ 3 from by ring] at this
  have hdf : LeadInf ((m : ℤ) - 1) ((m : 𝕜) * lam) (RF.deriv f) := by
    have := hf.deriv
    rwa [show (((m : ℕ) : ℤ) : 𝕜) = (m : 𝕜) from by push_cast; ring] at this
  have h2df : LeadInf ((m : ℤ) - 1) (2 * (m : 𝕜) * lam) (2 * RF.deriv f) := by
    have := hdf.C_mul 2
    rwa [show (RatFunc.C (2 : 𝕜) : RatFunc 𝕜) = 2 from by
      rw [show (2 : 𝕜) = ((2 : ℕ) : 𝕜) from by norm_num, map_natCast]; norm_num,
      show (2 : 𝕜) * ((m : 𝕜) * lam) = 2 * (m : 𝕜) * lam from by ring] at this
  have hdiv := h2df.div hden (pow_ne_zero 3 hlam)
  rw [ell]
  rwa [show ((m : ℤ) - 1) - 3 * (m : ℤ) = -2 * (m : ℤ) - 1 from by ring,
    show 2 * (m : 𝕜) * lam / lam ^ 3 = 2 * (m : 𝕜) * (lam ^ 2)⁻¹ from by field_simp] at hdiv

/-- Iterated differentiation: `d ↦ d − j` and `a ↦ a·(d)_j`. -/
theorem LeadInf.iter_deriv {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    ∀ j : ℕ, LeadInf (d - j) (a * ffR ((d : ℤ) : 𝕜) j) (RF.deriv^[j] h)
  | 0 => by simpa using hl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := (hl.iter_deriv j).deriv
    rw [show (((d - (j : ℤ) : ℤ)) : 𝕜) = ((d : ℤ) : 𝕜) - (j : 𝕜) from by push_cast; ring] at this
    rwa [show d - ((j : ℕ) : ℤ) - 1 = d - (((j + 1 : ℕ)) : ℤ) from by push_cast; ring,
      show (((d : ℤ) : 𝕜) - (j : 𝕜)) * (a * ffR ((d : ℤ) : 𝕜) j)
        = a * ffR ((d : ℤ) : 𝕜) (j + 1) from by rw [ffR_succ]; ring] at this

/-- The leading coefficient of `F_i` at infinity, up to the factor `λ^{−2}`:
`−(−2m)_i/(i−1)!` (plan_C §1.6, second bullet). -/
def jetCo (M : 𝕜) (i : ℕ) : 𝕜 := -(ffR (-2 * M) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹

/-- **The leading coefficient of the jet `F_i` at infinity** (plan_C §1.6, second bullet, in the
falling-factorial form): `F_i = −λ^{−2}(−2m)_i/(i−1)! · t^{−2m−i} + …`. -/
theorem jet_leadInf {f : RatFunc 𝕜} {m i : ℕ} {lam : 𝕜} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hlam : lam ≠ 0) (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-2 * (m : ℤ) - (i : ℤ)) (jetCo (m : 𝕜) i * (lam ^ 2)⁻¹) (jet f i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hit := (ell_leadInf hm hlam hf).iter_deriv j
  rw [show (((-2 * (m : ℤ) - 1 : ℤ)) : 𝕜) = -2 * (m : 𝕜) - 1 from by push_cast; ring] at hit
  have hco := hit.C_mul (((j.factorial : ℕ) : 𝕜))⁻¹
  have hdeg : -2 * (m : ℤ) - ((j + 1 : ℕ) : ℤ) = (-2 * (m : ℤ) - 1) - (j : ℕ) := by
    push_cast; ring
  have hcoe : (((j.factorial : ℕ) : 𝕜))⁻¹
      * (2 * (m : 𝕜) * (lam ^ 2)⁻¹ * ffR (-2 * (m : 𝕜) - 1) j)
      = jetCo (m : 𝕜) (j + 1) * (lam ^ 2)⁻¹ := by
    rw [jetCo, Nat.add_sub_cancel, ffR_succ_left]
    ring
  rw [jet, Nat.add_sub_cancel, mul_comm (RF.deriv^[j] (ell f)), hdeg, ← hcoe]
  exact hco

end JSP773.TriC6

end
