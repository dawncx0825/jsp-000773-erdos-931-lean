import JSP773.DRank43Comp
import JSP773.DRel

/-!
# Appendix D §4.3: soundness of the packed computations in `Comp43`

Each Boolean check of `JSP773.Comp43` is turned into a statement about residues mod `P`.
-/

namespace JSP773.DRank43

open Finset JSP773.Comp JSP773.Comp43 JSP773.DCheck

lemma S_eq : S = 48 := rfl

lemma P_pos : 0 < P := by decide

lemma packLoop_eq (x : ℕ) : ∀ f cur a acc, cur < P →
    packLoop x f cur a acc = acc + ∑ i ∈ range f, (cur * x ^ i % P) * 2 ^ (S * (a + i))
  | 0, cur, a, acc, _ => by simp [packLoop]
  | f + 1, cur, a, acc, hc => by
    rw [packLoop, packLoop_eq x f _ _ _ (Nat.mod_lt _ P_pos), sum_range_succ', Nat.shiftLeft_eq]
    have e : ∀ i, cur * x % P * x ^ i % P = cur * x ^ (i + 1) % P := by
      intro i; rw [Nat.mod_mul_mod, pow_succ', mul_assoc]
    simp only [e, pow_zero, mul_one, Nat.mod_eq_of_lt hc, add_zero]
    simp_rw [show ∀ i, a + 1 + i = a + (i + 1) from fun i => by omega]
    ring

lemma packRange_eq (w x amax : ℕ) :
    packRange w x amax = ∑ a ∈ range amax, (w * x ^ a % P) * 2 ^ (S * a) := by
  rw [packRange, packLoop_eq x amax _ 0 0 (Nat.mod_lt _ P_pos), zero_add]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.mod_mul_mod, zero_add]

lemma sum_digits_lt {T : ℕ} : ∀ (r : ℕ) {c : ℕ → ℕ}, (∀ a < r, c a < 2 ^ T) →
    ∑ a ∈ range r, c a * 2 ^ (T * a) < 2 ^ (T * r)
  | 0, _, _ => by simp
  | r + 1, c, hc => by
    rw [sum_range_succ]
    have h1 := sum_digits_lt r (fun a ha => hc a (by omega))
    have h2 : c r + 1 ≤ 2 ^ T := hc r (by omega)
    calc ∑ a ∈ range r, c a * 2 ^ (T * a) + c r * 2 ^ (T * r)
        < 2 ^ (T * r) + c r * 2 ^ (T * r) := by omega
      _ = (c r + 1) * 2 ^ (T * r) := by ring
      _ ≤ 2 ^ T * 2 ^ (T * r) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (T * (r + 1)) := by rw [← pow_add, Nat.mul_succ, Nat.add_comm]

lemma dig_of_sum {T r : ℕ} {c : ℕ → ℕ} (hc : ∀ a < r, c a < 2 ^ T) :
    ∀ j < r, dig T (∑ a ∈ range r, c a * 2 ^ (T * a)) j = c j := by
  set n := ∑ a ∈ range r, c a * 2 ^ (T * a)
  have hn : n >>> (T * r) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (sum_digits_lt r hc)
  have e := JSP773.DPack.eq_sum_dig (S := T) r hn
  exact JSP773.DPack.digits_unique r (a := dig T n) (b := c)
    (fun j _ => by rw [dig]; exact Nat.mod_lt _ (by positivity)) hc e.symm

lemma packRow_eq : ∀ row : List ℕ,
    packRow row = ∑ j ∈ range row.length, row.getD j 0 * 2 ^ (S * j)
  | [] => by simp [packRow]
  | x :: xs => by
    have ih := packRow_eq xs
    simp only [packRow, List.foldr_cons] at ih ⊢
    rw [ih, Nat.shiftLeft_eq, List.length_cons, sum_range_succ', sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    generalize S = T
    rw [mul_zero, pow_zero, mul_one, add_comm x]
    refine congrArg (· + x) (sum_congr rfl fun j _ => ?_)
    rw [Nat.mul_succ, pow_add, mul_assoc]

lemma dig_packRow {row : List ℕ} (h : ∀ j < row.length, row.getD j 0 < P) :
    ∀ j < row.length, dig S (packRow row) j = row.getD j 0 := by
  rw [packRow_eq]
  exact dig_of_sum fun j hj => lt_trans (h j hj) (by rw [S_eq]; decide)

/-- `xiPack`: the `α`-th packed row has digits `∑_t Φ_{αt} (W_t^e X_t^a mod P)`. -/
lemma xiPack_getD (K e n amax : ℕ) (Phi : List (List ℕ)) {α : ℕ} (hα : α < Phi.length)
    (hlen : (Phi.getD α []).length = n) :
    (xiPack K e n amax Phi).getD α 0 = ∑ a ∈ range amax,
      (∑ t ∈ range n, (Phi.getD α []).getD t 0 * (pw (Wn K t) e * Xn K t ^ a % P)) *
        2 ^ (S * a) := by
  simp only [xiPack]
  rw [List.getD_eq_getElem _ _ (by simpa using hα), List.getElem_map]
  rw [List.getD_eq_getElem _ _ hα] at hlen ⊢
  rw [dot_eq_sum _ _ (by simp [hlen]), hlen]
  have hlen' := hlen
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hp : ((List.range n).map fun t => packRange (pw (Wn K t) e) (Xn K t) amax).getD t 0 =
      packRange (pw (Wn K t) e) (Xn K t) amax := by
    rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp
  rw [hp, packRange_eq, mul_sum]
  refine sum_congr rfl fun a _ => by ring

/-- Bound for the exact digits. -/
lemma xi_digit_lt {n : ℕ} (hn : n * P * P ≤ 2 ^ S) {row : List ℕ} (hrow : ∀ t < n, row.getD t 0 < P)
    (v : ℕ → ℕ) : ∑ t ∈ range n, row.getD t 0 * (v t % P) < 2 ^ S := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  calc ∑ t ∈ range n, row.getD t 0 * (v t % P) < ∑ t ∈ range n, P * P := by
        refine sum_lt_sum_of_nonempty ⟨0, by simpa using hpos⟩ fun t ht => ?_
        exact Nat.mul_lt_mul'' (hrow t (mem_range.mp ht)) (Nat.mod_lt _ P_pos)
    _ = n * P * P := by rw [sum_const, card_range, smul_eq_mul, mul_assoc]
    _ ≤ 2 ^ S := hn

/-- `xiv` on a packed row, read in `ZMod P`. -/
theorem xiv_cast (K e n amax : ℕ) (Phi : List (List ℕ)) {α : ℕ} (hα : α < Phi.length)
    (hlen : (Phi.getD α []).length = n) (hP : ∀ t < n, (Phi.getD α []).getD t 0 < P)
    (hn : n * P * P ≤ 2 ^ S) {a : ℕ} (ha : a < amax) :
    ((xiv ((xiPack K e n amax Phi).getD α 0) a : ℕ) : ZMod P) =
      ∑ t ∈ range n, (((Phi.getD α []).getD t 0 : ℕ) : ZMod P) * ((Wn K t : ℕ) : ZMod P) ^ e *
        ((Xn K t : ℕ) : ZMod P) ^ a := by
  rw [xiv, xiPack_getD K e n amax Phi hα hlen,
    dig_of_sum (fun a _ => xi_digit_lt hn hP _) a ha, ZMod.natCast_mod]
  push_cast [ZMod.natCast_mod, pw_cast]
  refine sum_congr rfl fun t _ => by ring

/-- `matOk` unpacked. -/
lemma matOk_sound {n c : ℕ} {M : List (List ℕ)} (h : matOk n c M = true) :
    M.length = n ∧ ∀ i < n, (M.getD i []).length = c ∧ ∀ k < c, (M.getD i []).getD k 0 < P := by
  simp only [matOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hrow⟩ := h
  refine ⟨hl, fun i hi => ?_⟩
  have hm : M.getD i [] ∈ M := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨h1, h2⟩ := hrow _ hm
  refine ⟨h1, fun k hk => h2 _ ?_⟩
  have hk' : k < (M.getD i []).length := by omega
  rw [List.getD_eq_getElem (M.getD i []) 0 hk']; exact List.getElem_mem _

/-- The row lengths an `invOk` certificate forces. -/
lemma invOk_cols {r : ℕ} {rows : List (List ℕ)} {np qp : List ℕ} (h : invOk r rows np qp = true) :
    rows.length = r ∧ ∀ i < r, (rows.getD i []).length = np.length ∧
      ∀ k < np.length, (rows.getD i []).getD k 0 < P := by
  simp only [invOk, Bool.and_eq_true] at h
  exact matOk_sound h.1.1.1.1

/-- `invOk`: `rows · N ≡ I (mod P)` where `N_{kj} = dig(np_k, j)`. -/
theorem invOk_sound {r : ℕ} {rows : List (List ℕ)} {np qp : List ℕ} (h : invOk r rows np qp = true) :
    rows.length = r ∧ ∀ i < r, ∀ j < r,
      ∑ k ∈ range np.length, (((rows.getD i []).getD k 0 : ℕ) : ZMod P) *
        ((dig S (np.getD k 0) j : ℕ) : ZMod P) = if i = j then 1 else 0 := by
  simp only [invOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hmat, hc⟩, hP⟩, hdig⟩, hchk⟩ := h
  obtain ⟨hl, hrow⟩ := matOk_sound hmat
  refine ⟨hl, fun i hi j hj => ?_⟩
  have hi' : i < rows.length := hl ▸ hi
  obtain ⟨hd, hq⟩ := chk2_sound rows 0 hchk i hi'
  rw [zero_add] at hd hq
  obtain ⟨hlen, hlt⟩ := hrow i hi
  have hsum : ∑ k ∈ range np.length, (rows.getD i []).getD k 0 * np.getD k 0 =
      2 ^ (S * i) + P * qp.getD i 0 := by
    rw [← List.getD_eq_getElem _ [] hi'] at hd
    rw [← hd, dot_eq_sum _ _ hlen, hlen]
  have key := JSP773.DPack.packed_row (S := S) (A := 17) (T := 17) (U := S - 17) (r := r)
    (c := np.length) (P := P) (M := fun k => (rows.getD i []).getD k 0) (np := fun k => np.getD k 0)
    (q := qp.getD i 0) hi (fun k hk => lt_trans (hlt k hk) (by decide))
    (fun k hk => hdig _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _))
    hq (by decide) hc hP hsum j hj
  have e := congrArg (fun z : ℕ => (z : ZMod P)) key
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul, add_zero] at e
  rw [e]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (Ne.symm hij), if_neg hij]; simp

/-- The digits of a packed dot product are the dot products of the digits, when no digit can
carry: `M_k < 2^A`, each `np_k` has `r` digits `< 2^T`, and `c · 2^{A+T} ≤ 2^S`. -/
lemma dig_dot {A T r c : ℕ} {M np : ℕ → ℕ} (hM : ∀ k < c, M k < 2 ^ A)
    (hnp : ∀ k < c, digOk S T r (np k) = true) (hc : c * 2 ^ (A + T) ≤ 2 ^ S) :
    ∀ j < r, dig S (∑ k ∈ range c, M k * np k) j = ∑ k ∈ range c, M k * dig S (np k) j := by
  simp only [digOk, Bool.and_eq_true, beq_iff_eq] at hnp
  have hbound : ∀ j < r, ∑ k ∈ range c, M k * dig S (np k) j < 2 ^ S := by
    intro j hj
    calc ∑ k ∈ range c, M k * dig S (np k) j ≤ ∑ k ∈ range c, (2 ^ A - 1) * (2 ^ T - 1) := by
          refine sum_le_sum fun k hk => Nat.mul_le_mul ?_ ?_
          · have := hM k (mem_range.1 hk); omega
          · have := JSP773.DPack.dig_lt (hnp k (mem_range.1 hk)).2 hj; omega
      _ < 2 ^ S := by
          rw [sum_const, card_range, smul_eq_mul]
          have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
          have hlt : (2 ^ A - 1) * (2 ^ T - 1) < 2 ^ (A + T) := by
            rw [pow_add]
            calc (2 ^ A - 1) * (2 ^ T - 1) ≤ (2 ^ A - 1) * 2 ^ T := Nat.mul_le_mul_left _ (by omega)
              _ < 2 ^ A * 2 ^ T := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          rcases Nat.eq_zero_or_pos c with hc0 | hc0
          · subst hc0; simp
          · calc c * ((2 ^ A - 1) * (2 ^ T - 1)) < c * 2 ^ (A + T) :=
                  Nat.mul_lt_mul_of_pos_left hlt hc0
              _ ≤ 2 ^ S := hc
  have hre : ∑ k ∈ range c, M k * np k
      = ∑ j ∈ range r, (∑ k ∈ range c, M k * dig S (np k) j) * 2 ^ (S * j) := by
    calc ∑ k ∈ range c, M k * np k
        = ∑ k ∈ range c, ∑ j ∈ range r, M k * (dig S (np k) j * 2 ^ (S * j)) := by
          refine sum_congr rfl fun k hk => ?_
          conv_lhs => rw [JSP773.DPack.eq_sum_dig r (hnp k (mem_range.1 hk)).1]
          rw [Finset.mul_sum]
      _ = ∑ j ∈ range r, ∑ k ∈ range c, M k * (dig S (np k) j * 2 ^ (S * j)) := Finset.sum_comm
      _ = ∑ j ∈ range r, (∑ k ∈ range c, M k * dig S (np k) j) * 2 ^ (S * j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact sum_congr rfl fun k _ => by ring
  rw [hre]
  exact dig_of_sum hbound

/-- `digsEq i n j x`: digits `j, .., j + n - 1` of `x` are `δ_{· i}` mod `P`. -/
lemma digsEq_sound {i : ℕ} : ∀ (n j x : ℕ), digsEq i n j x = true →
    ∀ t < n, dig S x t % P = if j + t = i then 1 else 0
  | 0, _, _, _, _, ht => absurd ht (by omega)
  | n + 1, j, x, h, t, ht => by
    simp only [digsEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simpa [dig, Nat.add_zero, decide_eq_true_eq] using h.1
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hx : dig S x (t' + 1) = dig S (x >>> S) t' := by
        simp only [dig]
        congr 1
        rw [show S * (t' + 1) = S + S * t' by ring, Nat.shiftRight_add]
      rw [hx, digsEq_sound n (j + 1) (x >>> S) h.2 t' (by omega)]
      congr 1
      simp only [eq_iff_iff]
      omega

/-- `allIdx` unpacked. -/
lemma allIdx_sound {α : Type} {l : List α} {f : ℕ → α → Bool} (h : allIdx l f = true) :
    ∀ i (hi : i < l.length), f i l[i] = true := by
  intro i hi
  simp only [allIdx, List.all_eq_true, List.mem_range] at h
  have := h i hi
  rwa [List.getElem?_eq_getElem hi] at this

lemma invOk2_cols {r : ℕ} {rows : List (List ℕ)} {np : List ℕ} (h : invOk2 r rows np = true) :
    rows.length = r ∧ ∀ i < r, (rows.getD i []).length = np.length ∧
      ∀ k < np.length, (rows.getD i []).getD k 0 < P := by
  simp only [invOk2, Bool.and_eq_true] at h
  exact matOk_sound h.1.1.1

/-- `invOk2`: `rows · N ≡ I (mod P)` where `N_{kj} = dig(np_k, j)`, with no `qp`. -/
theorem invOk2_sound {r : ℕ} {rows : List (List ℕ)} {np : List ℕ} (h : invOk2 r rows np = true) :
    rows.length = r ∧ ∀ i < r, ∀ j < r,
      ∑ k ∈ range np.length, (((rows.getD i []).getD k 0 : ℕ) : ZMod P) *
        ((dig S (np.getD k 0) j : ℕ) : ZMod P) = if i = j then 1 else 0 := by
  simp only [invOk2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hmat, hc⟩, hdig⟩, hchk⟩ := h
  obtain ⟨hl, hrow⟩ := matOk_sound hmat
  refine ⟨hl, fun i hi j hj => ?_⟩
  have hi' : i < rows.length := hl ▸ hi
  obtain ⟨hlen, hlt⟩ := hrow i hi
  have hrw : dot (rows.getD i []) np = ∑ k ∈ range np.length, (rows.getD i []).getD k 0 * np.getD k 0 := by
    rw [dot_eq_sum _ _ hlen, hlen]
  have hchk' : digsEq i r 0 (dot (rows.getD i []) np) = true := by
    rw [List.getD_eq_getElem _ [] hi']
    exact allIdx_sound hchk i hi'
  have hd := digsEq_sound r 0 _ hchk' j hj
  rw [hrw] at hd
  have hdd := dig_dot (A := 17) (T := 17) (r := r) (c := np.length)
    (M := fun k => (rows.getD i []).getD k 0) (np := fun k => np.getD k 0)
    (fun k hk => lt_trans (hlt k hk) (by decide))
    (fun k hk => hdig _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _))
    hc j hj
  rw [hdd] at hd
  have e := congrArg (fun z : ℕ => (z : ZMod P)) hd
  simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_mod] at e
  rw [e]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (by omega), if_neg hij]; simp

end JSP773.DRank43
