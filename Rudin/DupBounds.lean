/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Coordinate
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


namespace Rudin.Elliptic.Split
open Real

variable (E : Split)

/-- The loss keeps the factor C² rather than substituting B². -/
def loss := 4*E.B^4*E.C^2

theorem loss_pos : 0 < E.loss := by
  have := E.small
  have := E.pos
  unfold loss
  positivity

theorem loss_le : E.loss ≤ 4*E.B^6 := by
  rw [loss,show 4*E.B^6 = 4*E.B^4*E.B^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ E.small.le E.large.le _) (by positivity)

noncomputable def error := log (E.loss:ℝ)/3
theorem error_nonneg : 0 ≤ E.error :=
  div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ E.loss from E.loss_pos))) (by norm_num)

namespace Coord
variable {E} (z : E.Coord)

theorem double_upper : z.double.u ≤ z.u^4 := by
  have h₁ := z.gp
  have hl : z.double.u ≤ z.f := by
    rw [←z.num]
    exact le_mul_of_one_le_right z.double.up.le (by omega)
  have he := sub_le_self (z.u^2)
    (mul_nonneg (mul_pos E.pos E.small).le (sq_nonneg z.v))
  have hh := pow_le_pow_left₀ z.det.1.le he 2
  rw [←pow_mul] at hh
  exact hl.trans hh

theorem double_lower : z.u^4 ≤ E.loss*z.double.u := by
  have hl := pow_le_pow_left₀ (mul_nonneg E.left.le (sq_nonneg z.u)) z.det.2 2
  have h₁ : E.A^2*z.u^4 ≤ E.B^2*z.f := by unfold f F; linarith only [hl]
  have hpos := E.pos
  have hc := E.small
  have ha := E.left
  have h₂ := Int.le_of_dvd (by positivity) z.gd
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [←z.num] at h₁
  unfold loss
  have hp := z.double.up
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ E.B^2*z.double.u)]

noncomputable def h := log (z.u:ℝ)

theorem hp : (0:ℝ) < z.u := by exact_mod_cast z.up

theorem h_nonneg : 0 ≤ z.h := log_nonneg (by exact_mod_cast (show 1 ≤ z.u from z.up))

theorem h_double :
    4*z.h-3*E.error ≤ z.double.h ∧ z.double.h ≤ 4*z.h := by
  have hl : (0:ℝ) < E.loss := by exact_mod_cast E.loss_pos
  have hu := z.hp
  have hv := z.double.hp
  have h₁ := log_le_log hv (by exact_mod_cast z.double_upper : (z.double.u:ℝ) ≤ (z.u:ℝ)^4)
  have h₂ := log_le_log (by positivity : 0 < (z.u:ℝ)^4)
    (by exact_mod_cast z.double_lower : (z.u:ℝ)^4 ≤ E.loss*(z.double.u:ℝ))
  rw [log_mul hl.ne' hv.ne',log_pow] at h₂
  rw [log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  unfold h error
  constructor <;> linarith only [h₁,h₂]

end Coord
end Rudin.Elliptic.Split
