/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Pivots
public import Rudin.ProfileKernel

@[expose] public section


/-! Conservative choices in the twelve-mark average. When the measured
order alone is positive and at least four, use three flags at each of
the two weights. In all other cases use only weight zero. -/
namespace Rudin.Profile
open Distances Distances.Local
noncomputable section

def idle (d : ℝ) := gain 0 d 0 S₀

def flags (s : ℝ) := (gain s (s-1) (t₀*s) S₀ + gain s (s-1) (t₁*s) S₁)/4

def allocation (u : ℝ) (r : Edges) (t : Fin 3) : ℝ :=
  if spread r = 0 then
    if u = 0 then idle 0 else idle (-1/2)
  else if normalized r t = 0 then idle (spread r/4 - 1)
  else if 4 ≤ spread r then flags (spread r)
  else (idle (spread r/3-1) + idle (spread r-1))/2

theorem idle_eq (x : ℝ) : idle x = theta * min 0 x := zero_weight le_rfl _ _

theorem idle_neg (x : ℝ) : idle (x-1) = -(theta * max 0 (1-x)) := by
  rw [idle_eq]
  rcases le_or_gt 1 x with h|h
  · rw [min_eq_left (by linarith : 0 ≤ x-1),max_eq_left (by linarith : 1-x ≤ 0)]
    ring
  · rw [min_eq_right (by linarith : x-1 ≤ 0),max_eq_right (by linarith : 0 ≤ 1-x)]
    ring

theorem flags_lower {s : ℝ} (hs : 4 ≤ s) : gainRate*s ≤ flags s := by
  unfold flags gainRate
  linarith only [lower_gain hs le_rfl (by norm_num [t₀] : 0 < t₀) S₀,
    lower_gain hs le_rfl (by norm_num [t₁] : 0 < t₁) S₁]

theorem admissible (u : ℝ) (r : Edges) : Gain u r (allocation u r) := by
  constructor
  · intro hs hu t
    simp [allocation,hs,hu,idle_eq]
  · intro hs t
    rw [allocation,ite_eq_left hs]
    split <;> norm_num [idle_eq,theta_value]
  · intro hs t
    have hh := spread_nonneg r
    rw [allocation,ite_eq_right (by linarith : spread r ≠ 0)]
    split
    next ht =>
      rw [ht,mul_zero,idle_eq,min_eq_left (by linarith : 0 ≤ spread r/4-1),mul_zero]
    next =>
      have h₁ : normalized r t ≤ spread r := by unfold normalized spread; linarith only [le_high r t]
      exact (mul_le_mul (rate_ok.le) h₁ (normalized_nonneg _ _) (by
        linarith only [rate_bound])).trans (flags_lower hs)
  · intro hs hu t ht
    rw [allocation,ite_eq_right hs.ne',ite_eq_right ht.ne',ite_eq_right hu.not_ge,
      idle_neg,idle_neg,lossA]
    exact le_of_eq (by ring)
  · intro hs _ t ht
    rw [allocation,ite_eq_right hs.ne',ite_eq_left ht,idle_neg,lossBC]

end
end Rudin.Profile
