import JSP773.TriF0
import JSP773.TriD3

/-!
# Soundness of the rational-root / mod-`p` fallback

The statement to be reached is the one `JSP773.TriD.classPolyG_ne_zero_of_norootOKG` reaches, with
the same hypotheses, so that it can be substituted for it:

  `ph (classPolyG c S T I J) m n ≠ 0`  for `0 < m`, `ln·m ≤ ld·n`, `hd·n ≤ hn·m`.

Three ingredients:

* `ph_ne_zero_of_sameSign` — the Bernstein sign test for an **arbitrary** coefficient list.  This
  is the body of `JSP773.TriD.classPolyG_ne_zero_of_norootOKG`, which is welded to `classPolyG`;
  here it is needed for the linear forms of the divided-out roots.
* `ph_mulRoots`, `ph_map_mul` — the exact factorisation `P = cont · ∏(l·N − h·M) · Qc` is turned
  into a factorisation of the value.
* `ph_ne_zero_of_modPairsOK` — the mod-`p` half.  `ph` is a congruence for `Int.ModEq` in both
  arguments (`ph_modEq`), so a zero at a slope `n/m` would give a projective zero of `Qc` mod `p`
  at `(m mod p : n mod p)`; that point is `(0 : 0)` only if `p` divides both `m` and `n`, which
  `Int.exists_gcd_one` excludes after dividing by `gcd(m, n)` (`JSP773.TriC3.ph_smul`).
  No field, no `ZMod`, and no primality of `p` is used.
-/

namespace JSP773.TriF

open JSP773.TriC0 JSP773.TriC3 JSP773.TriD

/-! ## The Bernstein sign test for an arbitrary coefficient list -/

/-- **`norootOK`'s soundness, list-generic.**  If the Bernstein transform of `P` over
`[ln/ld, hn/hd]` has coefficients of one strict sign then `P` has no zero at any slope of the
closed range.  (`JSP773.TriD.classPolyG_ne_zero_of_norootOKG` is this with `P = classPolyG …`.) -/
theorem ph_ne_zero_of_sameSign {ln ld hn hd : ℤ} (hint : intervalOK ln ld hn hd = true)
    {P : List ℤ} (hsign : sameSign (bern hd ld hn ln P) = true)
    {m n : ℤ} (hm : 0 < m) (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph P m n ≠ 0 := by
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  have hUV := uv_pos hΔ hm hlo hhi
  rw [sameSign, Bool.and_eq_true, Bool.or_eq_true] at hsign
  obtain ⟨hne, hsg⟩ := hsign
  have hne' : bern hd ld hn ln P ≠ [] := by
    intro hcon
    rw [hcon] at hne
    simp at hne
  have hmain : ph (bern hd ld hn ln P) (ld * n - ln * m) (hn * m - hd * n) ≠ 0 := by
    rcases hsg with hsg | hsg
    · have := ph_lt_zero_of_allNeg hU hV hUV _ hne'
        (by
          intro a ha
          rw [allNeg, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
    · have := ph_pos_of_allPos hU hV hUV _ hne'
        (by
          intro a ha
          rw [allPos, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
  rw [ph_bern_eq] at hmain
  intro hcon
  rw [hcon, mul_zero] at hmain
  exact hmain rfl

/-! ## The divided-out linear factors -/

/-- The linear form of a candidate root evaluates to `linVal`. -/
theorem ph_linForm (r : ℤ × ℤ) (M N : ℤ) : ph (linForm r) M N = linVal r M N := by
  rw [linForm, ph_cons, ph_cons, ph_nil, linVal]
  simp only [List.length_cons, List.length_nil, pow_zero]
  ring

/-- **`mulRoots` computes the product with the linear forms.** -/
theorem ph_mulRoots : ∀ (roots : List (ℤ × ℤ)) (A : List ℤ) (M N : ℤ),
    ph (mulRoots roots A) M N = rootsVal roots M N * ph A M N
  | [], A, M, N => by rw [mulRoots, rootsVal, one_mul]
  | r :: rs, A, M, N => by
    rw [mulRoots, ph_mulLin, ph_mulRoots rs A M N, rootsVal, linVal]
    ring

/-- A candidate root certified outside the closed range contributes a nonzero linear factor. -/
theorem linVal_ne_zero {ln ld hn hd : ℤ} (hint : intervalOK ln ld hn hd = true) {r : ℤ × ℤ}
    (hr : linOutside ln ld hn hd r = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    linVal r m n ≠ 0 := by
  rw [← ph_linForm]
  rw [linOutside] at hr
  exact ph_ne_zero_of_sameSign hint hr hm hlo hhi

/-- The whole product of the divided-out linear forms is nonzero on the closed range. -/
theorem rootsVal_ne_zero {ln ld hn hd : ℤ} (hint : intervalOK ln ld hn hd = true) {m n : ℤ}
    (hm : 0 < m) (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ∀ roots : List (ℤ × ℤ), roots.all (linOutside ln ld hn hd) = true →
      rootsVal roots m n ≠ 0
  | [], _ => by rw [rootsVal]; exact one_ne_zero
  | r :: rs, hall => by
    rw [List.all_cons, Bool.and_eq_true] at hall
    rw [rootsVal]
    exact mul_ne_zero (linVal_ne_zero hint hall.1 hm hlo hhi)
      (rootsVal_ne_zero hint hm hlo hhi rs hall.2)

/-! ## The mod-`p` test -/

/-- `ph` is a congruence for `Int.ModEq` in both arguments. -/
theorem ph_modEq (p : ℤ) : ∀ (Q : List ℤ) {m m' n n' : ℤ}, m ≡ m' [ZMOD p] → n ≡ n' [ZMOD p] →
    ph Q m n ≡ ph Q m' n' [ZMOD p]
  | [], _, _, _, _, _, _ => by rw [ph_nil, ph_nil]
  | q :: R, m, m', n, n', hm, hn => by
    rw [ph_cons, ph_cons]
    exact Int.ModEq.add (Int.ModEq.mul_left q (Int.ModEq.pow R.length hm))
      (Int.ModEq.mul hn (ph_modEq p R hm hn))

/-- **The mod-`p` test rules out a zero at a slope in lowest terms.** -/
theorem ph_ne_zero_of_modPairsOK_coprime {p : ℤ} {Q : List ℤ} (hp : 1 < p)
    (h : modPairsOK p Q = true) {m n : ℤ} (hcop : Int.gcd m n = 1) :
    ph Q m n ≠ 0 := by
  intro hzero
  have hp0 : (0 : ℤ) < p := by omega
  have ha0 : 0 ≤ m % p := Int.emod_nonneg _ (by omega)
  have hb0 : 0 ≤ n % p := Int.emod_nonneg _ (by omega)
  have hap : m % p < p := Int.emod_lt_of_pos _ hp0
  have hbp : n % p < p := Int.emod_lt_of_pos _ hp0
  rw [modPairsOK, List.all_eq_true] at h
  have hrow : modRowOK p Q (m % p) = true := by
    have := h (m % p).toNat (List.mem_range.mpr (by omega))
    simpa [Int.toNat_of_nonneg ha0] using this
  rw [modRowOK, List.all_eq_true] at hrow
  have hpair : modPairOK p Q (m % p) (n % p) = true := by
    have := hrow (n % p).toNat (List.mem_range.mpr (by omega))
    simpa [Int.toNat_of_nonneg hb0] using this
  rw [modPairOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hpair
  rcases hpair with ⟨h1, h2⟩ | h2
  · -- `p` divides both `m` and `n`, contradicting `gcd (m, n) = 1`
    have hdm : p ∣ m := Int.dvd_of_emod_eq_zero h1
    have hdn : p ∣ n := Int.dvd_of_emod_eq_zero h2
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    have hd1 : p ∣ (1 : ℤ) := by
      rw [← huv]
      exact dvd_add (Dvd.dvd.mul_left hdm u) (Dvd.dvd.mul_left hdn v)
    have := Int.le_of_dvd one_pos hd1
    omega
  · -- the value is `≡ 0` mod `p` at the projective point, contradicting the scan
    refine h2 ?_
    have hcong : ph Q (m % p) (n % p) ≡ ph Q m n [ZMOD p] :=
      ph_modEq p Q (Int.emod_emod m p) (Int.emod_emod n p)
    rw [hzero] at hcong
    exact Int.emod_eq_zero_of_dvd (Int.modEq_zero_iff_dvd.mp hcong)

/-- **The mod-`p` test rules out a zero at every slope.**  The reduction to lowest terms is
`Int.exists_gcd_one` together with the homogeneity `JSP773.TriC3.ph_smul`. -/
theorem ph_ne_zero_of_modPairsOK {p : ℤ} {Q : List ℤ} (hp : 1 < p) (h : modPairsOK p Q = true)
    {m n : ℤ} (hm : m ≠ 0) : ph Q m n ≠ 0 := by
  have hg : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n hm
  obtain ⟨m', n', hcop, hme, hne⟩ := Int.exists_gcd_one hg
  set d : ℕ := Int.gcd m n with hdeq
  clear_value d
  have hd0 : ((d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  intro hzero
  rw [hme, hne, mul_comm m' ((d : ℕ) : ℤ), mul_comm n' ((d : ℕ) : ℤ), ph_smul] at hzero
  rcases mul_eq_zero.mp hzero with h' | h'
  · exact pow_ne_zero _ hd0 h'
  · exact ph_ne_zero_of_modPairsOK_coprime hp h hcop h'

/-! ## The checker -/

/-- **Soundness of the fallback (list level).**  If `norootRatOK` passes then `P` has no zero at
any slope `n/m` of the closed range `[ln/ld, hn/hd]`.  Only rationality of the slope is used: the
real zero that `JSP773.TriD.norootOKG` would have to exclude may well be there. -/
theorem ph_ne_zero_of_norootRatOK {ln ld hn hd cont p : ℤ} {roots : List (ℤ × ℤ)} {Qc P : List ℤ}
    (h : norootRatOK ln ld hn hd cont roots Qc p P = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph P m n ≠ 0 := by
  rw [norootRatOK] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hint, hc0⟩, hp⟩, hroots⟩, heq⟩, hmod⟩ := h
  rw [heq, ph_map_mul, ph_mulRoots]
  exact mul_ne_zero hc0
    (mul_ne_zero (rootsVal_ne_zero hint hm hlo hhi roots hroots)
      (ph_ne_zero_of_modPairsOK hp hmod hm.ne'))

/-- **Soundness of the fallback on a certificate**: the drop-in replacement for
`JSP773.TriD.classPolyG_ne_zero_of_norootOKG`, same hypotheses, same conclusion. -/
theorem classPolyG_ne_zero_of_norootRatOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    {cont p : ℤ} {roots : List (ℤ × ℤ)} {Qc : List ℤ}
    (h : norootRatOKG c S T ln ld hn hd I J cont roots Qc p = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph (classPolyG c S T I J) m n ≠ 0 :=
  ph_ne_zero_of_norootRatOK h hm hlo hhi

/-- **The bridge from a class-polynomial replay to the checker on the certificate.**  A data module
replays `classPolyG c S T I J = P` (as `JSP773.Cert.TriDSmall.classPolyG_eq` does) and
`norootRatOK … P = true` separately, each by `decide +kernel`; this joins them. -/
theorem norootRatOKG_of_classPolyG_eq {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    {cont p : ℤ} {roots : List (ℤ × ℤ)} {Qc P : List ℤ} (hP : classPolyG c S T I J = P)
    (h : norootRatOK ln ld hn hd cont roots Qc p P = true) :
    norootRatOKG c S T ln ld hn hd I J cont roots Qc p = true := by
  rw [norootRatOKG, hP]
  exact h

#print axioms ph_ne_zero_of_norootRatOK
#print axioms classPolyG_ne_zero_of_norootRatOKG

end JSP773.TriF
