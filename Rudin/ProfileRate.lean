/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.RateLogs
public import Rudin.GainMean

@[expose] public section


/-! The two-layer profile from Section 2.4. The estimates here use
the closed forms of the tent integrals. -/
namespace Rudin.Profile
open Real
noncomputable section

def T : ℝ := 4.666
def a : ℝ := 1.555
def b : ℝ := 3.408
def t₀ : ℝ := 0.419
def t₁ : ℝ := 0.285
def R : ℝ := 1-1/T+1/a-1/b
def S₀ := log (4/3)/4
def S₁ := S₀ + log 3/2

theorem ordered : 1 < a ∧ a < b ∧ b < T ∧ T < 5 := by norm_num [a,b,T]

theorem mass_pos : 0 < R := by norm_num [R,T,a,b]

theorem fraction : (1/a-1/b)/R = theta := rfl

def clamp (l u x : ℝ) := max l (min u x)
def J (t l u : ℝ) :=
  let v := clamp l u (1/t)
  t*log (v*v/l/u)+2*(1/v-1/u)
def correction (t : ℝ) :=
  let l := clamp a b (3/4/t)
  let v := clamp a b (1/t)
  let u := clamp a b (5/4/t)
  (-3)*(1/l-1/v)+5*(1/v-1/u)+4*t*log (v*v/l/u)

def contribution (t S : ℝ) :=
  (J t 1 T + J t a b - 2*S*t - correction t/2) / (8*R)

def gainRate := contribution t₀ S₀ + contribution t₁ S₁

set_option maxHeartbeats 1500000 in
theorem rate_bound : 0.10237809 < gainRate := by
  norm_num [gainRate,contribution,J,S₁,S₀,correction,clamp,t₀,t₁,a,b,T,R,
    max_def,min_def]
  linarith only [rate0.1,rate0.2,rate1.1,rate1.2,rate2.1,rate2.2,rate3.1,rate3.2,
    rate4.1,rate4.2,rate5.1,rate5.2,rate6.1,rate6.2,log_three_lt_d9,log_three_gt_d9]

theorem rate_ok : Distances.Local.rate < gainRate := by
  unfold Distances.Local.rate
  linarith only [rate_bound]

end
end Rudin.Profile
