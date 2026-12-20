/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Marks

@[expose] public section


/-! The Hermitian form in the new coordinates and the six target
lines. The two groups of three are distinguished by w³ = 1 or −1. -/
namespace Rudin.Distances.Cover
open Complex
open scoped ComplexConjugate
noncomputable section

def form (x y : ℂ) : ℝ := (normSq x + normSq y + normSq (x+y))/Real.sqrt 3

theorem form_expanded (x y : ℂ) :
    form x y = (2*normSq x+2*normSq y+2*(x*conj y).re)/Real.sqrt 3 := by
  rw [form,normSq_add]
  ring

theorem metric_det :
    (2/Real.sqrt 3)^2 - (1/Real.sqrt 3)^2 = 1 := by
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem mark_norm (w : ℂ) : form (X w) (Y w) = Real.sqrt 3*(1+normSq w) := by
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [form,div_eq_iff hp.ne',mul_right_comm,←sq,he,X,Y,←zeta_conj]
  simp [normSq_apply,zeta]
  linear_combination ((w.re^2+2*w.re+w.im^2+1)/2)*he

theorem mark_norm_bound (w : ℂ) :
    form (X w) (Y w) ≤ 2*Real.sqrt 3*(max 1 ‖w‖)^2 := by
  rw [mark_norm,Complex.normSq_eq_norm_sq,mul_assoc,mul_left_comm]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_max_left 1 ‖w‖) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 ‖w‖) 2
  nlinarith [mul_le_mul_of_nonneg_left (show 1 + ‖w‖^2 ≤ 2*(max 1 ‖w‖)^2 by linarith)
    (Real.sqrt_nonneg 3)]

private theorem y_eq (w : ℂ) : Y w = zeta+(1+zeta)*w := by
  unfold Y
  linear_combination -w*cube

theorem short_flags (w : ℂ) : X w * Y w * (X w + Y w) = w^3-1 := by
  rw [y_eq,X]
  linear_combination -(w-1)*(w+1)^2*cube

theorem long_flags (w : ℂ) :
    (X w-Y w)*(2*X w+Y w)*(X w+2*Y w) = 3*(2*zeta+1)*(w^3+1) := by
  rw [y_eq,X]
  linear_combination -(w+1)^3*(2*zeta+1)*cube

theorem flags_iff (w : ℂ) : w^6 = 1 ↔
    X w = 0 ∨ Y w = 0 ∨ X w + Y w = 0 ∨
    X w - Y w = 0 ∨ 2*X w + Y w = 0 ∨ X w + 2*Y w = 0 := by
  have hz : (2*zeta+1) ≠ 0 := by
    intro he
    apply zeta_ne
    linear_combination -cube + he
  have he : X w * Y w * (X w+Y w) * ((X w-Y w)*(2*X w+Y w)*(X w+2*Y w))
      = 3*(2*zeta+1)*(w^6-1) := by
    rw [short_flags,long_flags]
    ring
  have hh := congrArg (fun z : ℂ => z = 0) he
  simp only [mul_eq_zero,hz,OfNat.ofNat_ne_zero,false_or,sub_eq_zero,or_assoc] at hh
  simpa only [sub_eq_zero] using (Iff.of_eq hh).symm

theorem flag_norms :
    form 1 0 = 2/Real.sqrt 3 ∧ form 0 1 = 2/Real.sqrt 3 ∧ form 1 (-1) = 2/Real.sqrt 3 ∧
    form 1 1 = 6/Real.sqrt 3 ∧ form 1 (-2) = 6/Real.sqrt 3 ∧ form 2 (-1) = 6/Real.sqrt 3 := by
  norm_num [form,normSq_apply]

end
end Rudin.Distances.Cover
