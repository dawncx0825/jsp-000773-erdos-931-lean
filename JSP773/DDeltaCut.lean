import Mathlib.Tactic

/- The arithmetic equivalence only. The geometric column estimate is a separate step. -/
namespace JSP773.DDeltaCut

def delta (k B : ℤ) : ℤ := (B/2-1)*k - 3*B + B%2

def fee (B q : ℤ) : ℤ :=
  let h := 2*B/q
  q * (h*(h-1)/2) + h*(2*B-h*q)

def threshold (B d : ℤ) : ℤ :=
  let j := 1+d/(3*B)
  max 1 (1+(12*B*j-2*d)/(3*j*(j+1)))

private def F (B q x : ℤ) : ℤ := 12*B*x - 3*q*x*(x+1)

private lemma half_pair (h : ℤ) : 2*(h*(h-1)/2) = h*(h-1) := by
  have hm : h*(h-1)%2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod]
    rcases show h%2 = 0 ∨ h%2 = 1 by omega with h0|h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  omega

private lemma compare_F {B q d h j : ℤ} (hd : 0 < d) (hh : 0 ≤ h) (hj : 1 ≤ j)
    (hq : 0 < q) (lo : q*h ≤ 2*B) (hi : 2*B < q*(h+1))
    (dl : 6*B*(j-1) ≤ 2*d) (du : 2*d < 6*B*j) :
    F B q h < 2*d ↔ F B q j < 2*d := by
  unfold F
  rcases lt_trichotomy h j with e|e|e
  · have h1 := mul_le_mul_of_nonneg_left (show h+1 ≤ j by omega) hq.le
    have h2 := mul_pos (show 0 < q*j-2*B by omega) (show 0 < j+1 by omega)
    have h4 := mul_le_mul_of_nonneg_left (show h ≤ j-1 by omega)
      (show 0 ≤ 2*B from (mul_nonneg hq.le hh).trans lo)
    constructor
    · intro _; linarith only [dl,h2]
    · intro _
      rcases hh.eq_or_lt with he|hp
      · rw [← he]; simpa using hd
      · have ht := mul_pos (sub_pos.mpr hi) hp
        linarith only [dl,ht,h4]
  · rw [e]
  · have h1 := mul_le_mul_of_nonneg_left (show j+1 ≤ h by omega) hq.le
    have h2 := mul_nonneg (show 0 ≤ 2*B-q*(j+1) by omega) (show 0 ≤ j by omega)
    have h3 := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ h+1 by omega)
    have h4 := mul_le_mul_of_nonneg_left (show j ≤ h-1 by omega)
      (show 0 ≤ 2*B from (mul_nonneg hq.le hh).trans lo)
    constructor
    · intro bad; exfalso; linarith only [du,h3,h4,bad]
    · intro bad; exfalso; linarith only [du,h2,bad]

theorem fee_lt_iff {B q d : ℤ} (hb : 0 < B) (hq : 0 < q) (hd : 0 < d) :
    3*fee B q < d ↔ threshold B d ≤ q := by
  let h := 2*B/q
  let j := 1+d/(3*B)
  have hb3 : 0 < 3*B := by omega
  have hh : 0 ≤ h := Int.ediv_nonneg (by omega) hq.le
  have hj : 1 ≤ j := by unfold j; have := Int.ediv_nonneg hd.le hb3.le; omega
  have lo : q*h ≤ 2*B := by rw [mul_comm]; exact (Int.le_ediv_iff_mul_le hq).mp le_rfl
  have hi : 2*B < q*(h+1) := by
    rw [mul_comm q]; exact (Int.ediv_lt_iff_lt_mul hq).mp (show h < h+1 by omega)
  have dl : 6*B*(j-1) ≤ 2*d := by
    have t : (j-1)*(3*B) ≤ d := (Int.le_ediv_iff_mul_le hb3).mp (by unfold j; omega)
    linarith only [t]
  have du : 2*d < 6*B*j := by
    have t : d < j*(3*B) := (Int.ediv_lt_iff_lt_mul hb3).mp (by unfold j; omega)
    linarith only [t]
  have fe : 6 * fee B q = F B q h := by
    change 6*(q*(h*(h-1)/2)+h*(2*B-h*q)) = _
    unfold F
    linarith only [congrArg (fun x : ℤ => q*x) (half_pair h)]
  have pos : 0 < 3*j*(j+1) := by
    have : 0 < j := by omega
    positivity
  calc
    3*fee B q < d ↔ F B q h < 2*d := by omega
    _ ↔ F B q j < 2*d := compare_F hd hh hj hq lo hi dl du
    _ ↔ (12*B*j-2*d)/(3*j*(j+1)) < q := by
      rw [Int.ediv_lt_iff_lt_mul pos]; unfold F; constructor <;> intro hx <;> linarith only [hx]
    _ ↔ threshold B d ≤ q := by unfold threshold; dsimp [j]; omega

end JSP773.DDeltaCut
