module

public import Pivot.OddMiddleMarks

@[expose] public section

/-! PT5 geometry with step 4R and doubled positive roots. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinShort RudinWindow

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

def left : ℝ := r.x r.lo
def right : ℝ := r.x r.hi
def len : ℝ := r.right - r.left
def spread : ℝ := 2*r.right
def L : ℝ := r.len^2 / (4*R)
def H : ℝ := r.spread^2 / (4*R)

theorem ends : r.lo < r.hi :=
  show 0 < K-1 by have := r.many; omega

theorem left_pos : 0 < r.left := by unfold left; exact_mod_cast r.positive _

theorem right_pos : 0 < r.right := by unfold right; exact_mod_cast r.positive _

theorem len_pos : 0 < r.len := by
  unfold len left right
  exact sub_pos.mpr (by exact_mod_cast r.sorted r.ends)

theorem spread_pos : 0 < r.spread := mul_pos (by norm_num) r.right_pos

theorem L_pos : 0 < r.L := div_pos (pow_pos r.len_pos _) (by have := r.pos; positivity)

theorem H_pos : 0 < r.H := div_pos (pow_pos r.spread_pos _) (by have := r.pos; positivity)

theorem L_le_H : r.L ≤ r.H := by
  have le : r.len ≤ r.spread := by
    unfold len spread
    linarith only [r.left_pos,r.right_pos]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ r.len_pos.le le 2) (by positivity)

theorem wide (i : Fin K) : r.left ≤ r.x i ∧ (r.x i:ℝ) ≤ r.right := by
  unfold left right
  exact_mod_cast And.intro (r.sorted.monotone (r.below i)) (r.sorted.monotone (r.above i))

theorem span : r.len*(r.right+r.left) < 4*(R:ℝ)*Y K := by
  have thin : (8:ℝ)*(r.n r.hi:ℝ) < 3*(K:ℝ)^2 := by exact_mod_cast r.thin r.hi
  have e := congrArg (fun x : ℕ => (x:ℝ)) (r.pair r.ends.le)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (r.sorted r.ends).le,Nat.cast_add,
    Nat.cast_sub (r.mono r.ends).le,Nat.cast_ofNat] at e
  unfold len right left Y
  rw [e]
  have hR : (0:ℝ)<R := by exact_mod_cast r.pos
  linarith only [mul_lt_mul_of_pos_left thin hR,mul_nonneg hR.le (Nat.cast_nonneg (α:=ℝ) (r.n r.lo))]

theorem L_le : r.L ≤ Y K := by
  unfold L
  have p := r.pos
  rw [div_le_iff₀ (by positivity : (0:ℝ)<4*R)]
  have e : r.len ≤ r.right+r.left := by unfold len; linarith only [r.left_pos]
  nlinarith only [mul_le_mul_of_nonneg_left e r.len_pos.le,r.span]

theorem identity : r.L*r.H ≤ (Y K+r.L)^2 := by
  have p := r.pos
  have eq : r.L*r.H = (r.len*r.spread/(4*R))^2 := by
    unfold L H
    ring
  rw [eq]
  apply pow_le_pow_left₀ (div_nonneg (mul_nonneg r.len_pos.le r.spread_pos.le) (by positivity)) _ 2
  unfold L
  rw [←sub_le_iff_le_add,←sub_div,div_le_iff₀ (by positivity : (0:ℝ)<4*R)]
  have e : r.spread = r.len + (r.right+r.left) := by unfold spread len; ring
  rw [e]
  nlinarith only [r.span]

end Marks

end RudinOddMiddle
