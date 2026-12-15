/-!
# Certificate data for Appendix A §4, `4 ≤ k ≤ 12`

The nine weight rows of Appendix A §4, spread over the `k` grid levels (level `a` carries the
weight of distance `min a (k-1-a)`), together with the row `W` of binomial coefficients
`C(k-1, a)`, and the two Boolean checks of `verify_931_boundary.py`:

* `chkAll` is inequality (1) of A §4 cleared of denominators, for `q = 1, …, 10`:
  `R a · (q W b)² ≤ (A b · q + D·[W a = q W b]) · (q W b)² + B a · (W a)²`;
* `chkTail` is `R a ≤ 11 · A b`, which covers `q ≥ 11` by the linear term alone.

Both are checked by the kernel (`decide +kernel`); nothing here imports Mathlib.
-/

set_option maxRecDepth 20000

namespace JSP773.EqBA1.Tab

/-- Inequality (1) of A §4 for one triple `(a, b, q)`, over `Nat` with denominators cleared. -/
def chkOne (W A B R : List Nat) (D a b q : Nat) : Bool :=
  decide (R.getD a 0 * (q * W.getD b 0) ^ 2 ≤
    (A.getD b 0 * q + (if W.getD a 0 = q * W.getD b 0 then D else 0)) * (q * W.getD b 0) ^ 2
      + B.getD a 0 * W.getD a 0 ^ 2)

/-- Inequality (1) for all levels and all `q ≤ 10`. -/
def chkAll (W A B R : List Nat) (D : Nat) : Bool :=
  (List.range W.length).all fun a =>
    (List.range W.length).all fun b =>
      (List.range 10).all fun q => chkOne W A B R D a b (q + 1)

/-- `R a ≤ 11 · A b`: the linear term alone covers `q ≥ 11`. -/
def chkTail (A R : List Nat) : Bool :=
  (List.range R.length).all fun a =>
    (List.range A.length).all fun b => decide (R.getD a 0 ≤ 11 * A.getD b 0)

def W4 : List Nat := [1,3,3,1]
def A4 : List Nat := [1,2,2,1]
def B4 : List Nat := [0,1,1,0]
def R4 : List Nat := [2,4,4,2]
def D4 : Nat := 1
def W5 : List Nat := [1,4,6,4,1]
def A5 : List Nat := [27,54,86,54,27]
def B5 : List Nat := [0,9,32,9,0]
def R5 : List Nat := [54,90,126,90,54]
def D5 : Nat := 27
def W6 : List Nat := [1,5,10,10,5,1]
def A6 : List Nat := [1,2,4,4,2,1]
def B6 : List Nat := [0,1,1,1,1,0]
def R6 : List Nat := [2,4,6,6,4,2]
def D6 : Nat := 1
def W7 : List Nat := [1,6,15,20,15,6,1]
def A7 : List Nat := [1,2,4,6,4,2,1]
def B7 : List Nat := [0,1,2,3,2,1,0]
def R7 : List Nat := [2,4,7,9,7,4,2]
def D7 : Nat := 1
def W8 : List Nat := [1,7,21,35,35,21,7,1]
def A8 : List Nat := [1,2,4,5,5,4,2,1]
def B8 : List Nat := [0,1,1,2,2,1,1,0]
def R8 : List Nat := [2,4,5,8,8,5,4,2]
def D8 : Nat := 1
def W9 : List Nat := [1,8,28,56,70,56,28,8,1]
def A9 : List Nat := [1,2,3,5,7,5,3,2,1]
def B9 : List Nat := [0,1,1,1,4,1,1,1,0]
def R9 : List Nat := [2,3,5,7,11,7,5,3,2]
def D9 : Nat := 1
def W10 : List Nat := [1,9,36,84,126,126,84,36,9,1]
def A10 : List Nat := [1,2,3,5,6,6,5,3,2,1]
def B10 : List Nat := [0,1,1,1,2,2,1,1,1,0]
def R10 : List Nat := [2,3,5,6,9,9,6,5,3,2]
def D10 : Nat := 1
def W11 : List Nat := [1,10,45,120,210,252,210,120,45,10,1]
def A11 : List Nat := [1,2,3,5,7,9,7,5,3,2,1]
def B11 : List Nat := [0,1,1,1,2,3,2,1,1,1,0]
def R11 : List Nat := [2,3,5,7,10,11,10,7,5,3,2]
def D11 : Nat := 1
def W12 : List Nat := [1,11,55,165,330,462,462,330,165,55,11,1]
def A12 : List Nat := [1,1,2,4,6,7,7,6,4,2,1,1]
def B12 : List Nat := [0,0,1,1,1,3,3,1,1,1,0,0]
def R12 : List Nat := [1,1,4,6,7,11,11,7,6,4,1,1]
def D12 : Nat := 1

theorem chk4 : chkAll W4 A4 B4 R4 D4 = true := by decide +kernel
theorem tail4 : chkTail A4 R4 = true := by decide +kernel

theorem chk5 : chkAll W5 A5 B5 R5 D5 = true := by decide +kernel
theorem tail5 : chkTail A5 R5 = true := by decide +kernel

theorem chk6 : chkAll W6 A6 B6 R6 D6 = true := by decide +kernel
theorem tail6 : chkTail A6 R6 = true := by decide +kernel

theorem chk7 : chkAll W7 A7 B7 R7 D7 = true := by decide +kernel
theorem tail7 : chkTail A7 R7 = true := by decide +kernel

theorem chk8 : chkAll W8 A8 B8 R8 D8 = true := by decide +kernel
theorem tail8 : chkTail A8 R8 = true := by decide +kernel

theorem chk9 : chkAll W9 A9 B9 R9 D9 = true := by decide +kernel
theorem tail9 : chkTail A9 R9 = true := by decide +kernel

theorem chk10 : chkAll W10 A10 B10 R10 D10 = true := by decide +kernel
theorem tail10 : chkTail A10 R10 = true := by decide +kernel

theorem chk11 : chkAll W11 A11 B11 R11 D11 = true := by decide +kernel
theorem tail11 : chkTail A11 R11 = true := by decide +kernel

theorem chk12 : chkAll W12 A12 B12 R12 D12 = true := by decide +kernel
theorem tail12 : chkTail A12 R12 = true := by decide +kernel

end JSP773.EqBA1.Tab
