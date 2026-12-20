/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Envelope

@[expose] public section


namespace Rudin.Distances.Arch
open Real
noncomputable section

def penalty (s : Shape) (q A : ℕ) : ℝ :=
  if q*s.span < A then 0 else log (D s)/2

def limit (s : Shape) (q A : ℕ) : ℝ := 3/2*log 2 + log (D s) + penalty s q A

variable {s : Shape} {q A : ℕ} {z : Fin 4 → ℂ} {i : Fin 3}

theorem one_le (s : Shape) : 1 ≤ D s := by
  unfold D
  exact_mod_cast (show 1 ≤ s.span from s.pos)

theorem penalty_nonneg (s : Shape) (q A : ℕ) : 0 ≤ penalty s q A := by
  unfold penalty
  split
  · exact le_rfl
  · exact div_nonneg (log_nonneg (one_le s)) (by norm_num)

theorem penalty_le (s : Shape) (q A : ℕ) : penalty s q A ≤ extra s q A s.span := by
  unfold penalty D extra
  split_ifs <;> linarith [log_two_gt_d9]

theorem wide_bound (hv : Valid s q A) (i : Fin 3) :
    wide s i q A ≤ 2*C s i q A * (if q*s.span < A then 1 else D s) := by
  have hc := cpos hv i
  have hu : (q:ℝ) ≤ C s i q A := by
    unfold C Shape.value
    have hh := Nat.le_mul_of_pos_right q (s.interior i).1
    exact_mod_cast (show q ≤ A+q*s.location i by omega)
  rw [wide]
  split
  next he =>
    have hh : (q:ℝ)*D s ≤ C s i q A := by
      unfold D C Shape.value
      exact_mod_cast (show q*s.span ≤ A+q*s.location i by omega)
    linarith
  next =>
    have hh := one_le s
    nlinarith only [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ D s),
      mul_le_mul_of_nonneg_left hh hc.le]

theorem log_cost (hv : Valid s q A) (h : Slopes s i q A z) (t : Fin 3) :
    log (cost s i z t)/2 ≤ log (C s i q A) + limit s q A := by
  let T : ℝ := if q*s.span < A then 1 else D s
  have hc := cpos hv i
  have hd : 0 < D s := lt_of_lt_of_le zero_lt_one (one_le s)
  have ht : 0 < T := by unfold T; split <;> positivity
  have ht' : log T = 2*penalty s q A := by unfold T penalty; split_ifs <;> linarith [log_one]
  have hh : cost s i z t ≤ 2^3*(C s i q A)^2*(D s)^2*T := by
    apply (envelope hv h t).trans
    have hw : wide s i q A ≤ 2*C s i q A*T := wide_bound hv i
    linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C s i q A*(D s)^2)]
  have he := log_le_log (cost_pos h hv.positive t) hh
  rw [log_mul (by positivity) ht.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,ht'] at he
  push_cast at he
  unfold limit
  linarith only [he]

end
end Rudin.Distances.Arch
