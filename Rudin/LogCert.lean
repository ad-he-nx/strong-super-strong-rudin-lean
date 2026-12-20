/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A short rational log enclosure after scaling by a power of two.
Every bound used for the comparison is proved over the reals. -/
namespace Rudin.Profile
open Real
noncomputable section

def poly (t : ℝ) := t+t^3/3+t^5/5+t^7/7+t^9/9+t^11/11
def rem (t : ℝ) := |t|^13/(1-t^2)

theorem enclose {x t : ℝ} {k : ℤ} (ht : |t| < 1)
    (hx : x = (1+t)/(1-t) * 2^k) :
    2*(poly t-rem t)+k*log 2 ≤ log x ∧ log x ≤ 2*(poly t+rem t)+k*log 2 := by
  have hh := abs_le.mp (sum_range_sub_log_div_le ht 6)
  have he : (∑ i ∈ Finset.range 6, t^(2*i+1)/(2*(i:ℝ)+1)) = poly t := by
    norm_num [Finset.sum_range_succ,poly]
  rw [he] at hh
  have hl := abs_lt.mp ht
  have hn : (1+t)/(1-t) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  rw [hx,log_mul hn (by positivity),log_zpow]
  unfold rem
  constructor <;> linarith only [hh.1,hh.2]

theorem pi_log : 1.8378768 ≤ log (392699/62500) ∧ log (392699/62500) ≤ 1.8378769 := by
  have h := enclose (x:=392699/62500) (t:=-107301/892699) (k:=3) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

end
end Rudin.Profile
