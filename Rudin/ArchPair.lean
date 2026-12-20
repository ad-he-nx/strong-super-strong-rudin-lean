/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ArchLog
public import Rudin.SignAverage

@[expose] public section


/-! Flipping one sign turns the difference of two slopes into their
sum up to sign. Their product is rational after clearing denominators. -/
namespace Rudin.Distances.Arch
open Real
noncomputable section
variable {s : Shape} {q A : ℕ} {z : Fin 4 → ℂ} {i : Fin 3} {j k : Fin 4}

theorem delta_norm (s : Shape) (i : Fin 3) (j : Fin 4) :
    ‖(s.delta i j:ℂ)‖ = d s i j := by
  rcases le_or_gt j.val i.val with h|h
  · rw [s.delta_left i j h,norm_neg,Complex.norm_natCast]; rfl
  · rw [s.delta_right i j h,Complex.norm_natCast]; rfl

theorem sep_pos (s : Shape) (i : Fin 3) (hj : j < k) : 0 < s.separation i j k :=
  Nat.sub_pos_of_lt (s.ordered i hj)

theorem sep_eq (s : Shape) (i : Fin 3) (hj : j < k) :
    (s.delta i k:ℂ)-s.delta i j = s.separation i j k := by
  unfold Shape.delta Shape.separation
  rw [Nat.cast_sub (s.ordered i hj).le]
  push_cast
  ring

theorem identity (h : Slopes s i q A z) (hj : j < k) :
    (z j-z k)*(z j+z k)*(s.delta i j:ℂ)*s.delta i k =
    (s.value q A i:ℂ)*s.separation i j k := by
  rw [←sep_eq s i hj]
  linear_combination (s.delta i k:ℂ)*(h.centered j) - (s.delta i j:ℂ)*(h.centered k)

theorem pairProduct (h : Slopes s i q A z) (hj : j < k) (e : Choice) :
    pair s i (signed z e) j k * pair s i (signed z (flip j e)) j k =
    (C s i q A)^2*(s.separation i j k:ℝ)^2 := by
  have he := congrArg (fun w : ℂ => ‖w‖) (identity (z:=signed z e) (h.signed e) hj)
  simp only [norm_mul,delta_norm,Complex.norm_natCast] at he
  rw [pair,pair,flip_same,flip_other z e hj.ne,neg_sub_left,Complex.normSq_neg,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,C]
  have hh := congrArg (fun u : ℝ => u^2) he
  rw [add_comm (signed z e k)]
  linarith only [hh]

theorem pairMean (hv : Valid s q A) (h : Slopes s i q A z) (hj : j < k) :
    mean (fun e => log (pair s i (signed z e) j k)) =
    log (C s i q A) + log (s.separation i j k:ℝ) := by
  have hp (e : Choice) := pair_pos (z:=signed z e) (h.signed e) hv.positive hj.ne
  have hh := sep_pos s i hj
  rw [←mul_div_cancel_left₀ (log (C s i q A) + log (s.separation i j k:ℝ)) (by norm_num : (2:ℝ) ≠ 0)]
  apply mean_half (j:=j)
  intro e
  rw [←log_mul (hp _).ne' (hp _).ne',pairProduct h hj e,
    log_mul (pow_ne_zero _ (cpos hv i).ne') (by positivity),log_pow,log_pow]
  push_cast
  ring

end
end Rudin.Distances.Arch
