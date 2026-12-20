/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PureSigns

@[expose] public section


/-! Local deficit estimates at primes at least five. The only input
at this stage is the gain allowed for each measured term. -/
namespace Rudin.Distances.Local
noncomputable section

def rate : ℝ := 0.10237
def lossA (d : ℝ) := theta/2*(max 0 (1-d/3) + max 0 (1-d))
def lossBC (d : ℝ) := theta*max 0 (1-d/4)
def loss (d : ℝ) := (rate*d + lossA d + 2*lossBC d)/3

theorem theta_pos : 0 < theta := by rw [theta_value]; norm_num
theorem loss_first : loss 1 = rate/3 + 11*theta/18 := by
  norm_num [loss,lossA,lossBC]
  ring

theorem loss_positive : 0 < loss 1 := by rw [loss_first,theta_value,rate]; norm_num
theorem twice_loss : theta ≤ 2*loss 1 := by rw [loss_first,theta_value,rate]; norm_num

theorem loss_small {d : ℝ} (hd : 0 ≤ d) (hu : d < 4) : loss d ≤ theta := by
  rw [loss,lossA,lossBC,theta_value,rate,max_eq_right (by linarith : 0 ≤ 1-d/4)]
  have ha : max 0 (1-d/3) ≤ 1 := max_le (by norm_num) (by linarith)
  have hb : max 0 (1-d) ≤ 1 := max_le (by norm_num) (by linarith)
  linarith

theorem loss_decreasing {d : ℝ} (hd : 1 ≤ d) (hu : d < 4) : loss d ≤ loss 1 := by
  rw [loss_first,loss,lossA,lossBC,theta_value,rate,
    max_eq_right (by linarith : 0 ≤ 1-d/4),max_eq_left (by linarith : 1-d ≤ 0)]
  have hh : max 0 (1-d/3) ≤ 2/3 := max_le (by norm_num) (by linarith)
  linarith

/-- g is the mean gain over the twelve marks with the indicated
term measured. For b = 0 the unit configuration costs nothing. -/
structure Gain (b : ℝ) (r : Edges) (g : Fin 3 → ℝ) : Prop where
  clean : spread r = 0 → b = 0 → ∀ t, 0 ≤ g t
  unit : spread r = 0 → ∀ t, -(theta/2) ≤ g t
  large : 4 ≤ spread r → ∀ t, rate * normalized r t ≤ g t
  active : 0 < spread r → spread r < 4 → ∀ t, 0 < normalized r t →
    -lossA (spread r) ≤ g t
  inactive : 0 < spread r → spread r < 4 → ∀ t, normalized r t = 0 →
    -lossBC (spread r) ≤ g t

def deficit (r : Edges) (g : Fin 3 → ℝ) :=
  ((rate * normalized r 0 - g 0) + (rate * normalized r 1 - g 1) +
   (rate * normalized r 2 - g 2))/3

namespace Gain
variable {b : ℝ} {r : Edges} {g : Fin 3 → ℝ} (h : Gain b r g)
include h

theorem positive (hr : Peak r) (hs : 0 < spread r) (hu : spread r < 4) :
    deficit r g ≤ loss (spread r) := by
  have ha (t) (ht : normalized r t = spread r) : rate*normalized r t - g t ≤
      rate*spread r + lossA (spread r) := by
    rw [ht]
    linarith only [h.active hs hu t (by rwa [ht])]
  have hb (t) (ht : normalized r t = 0) : rate*normalized r t - g t ≤ lossBC (spread r) := by
    rw [ht,mul_zero]
    linarith only [h.inactive hs hu t ht]
  unfold deficit loss
  rcases hr with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩
  · linarith only [ha 0 h₀,hb 1 h₁,hb 2 h₂]
  · linarith only [hb 0 h₀,ha 1 h₁,hb 2 h₂]
  · linarith only [hb 0 h₀,hb 1 h₁,ha 2 h₂]

theorem zero (hs : spread r = 0) (hb : Step b) : deficit r g ≤ theta/2*b := by
  have he (t : Fin 3) : normalized r t = 0 := by
    apply le_antisymm _ (normalized_nonneg _ _)
    unfold normalized
    unfold spread at hs
    linarith only [hs,le_high r t]
  unfold deficit
  simp only [he,mul_zero,zero_sub]
  rcases hb with hh|hh
  · rw [hh,mul_zero]
    linarith only [h.clean hs hh 0,h.clean hs hh 1,h.clean hs hh 2]
  · linarith only [h.unit hs 0,h.unit hs 1,h.unit hs 2,
      mul_le_mul_of_nonneg_left hh theta_pos.le]

theorem large_nonpos (hs : 4 ≤ spread r) : deficit r g ≤ 0 := by
  unfold deficit
  linarith only [h.large hs 0,h.large hs 1,h.large hs 2]

theorem coarse (hr : Peak r) (hb : 2 ≤ b) : deficit r g ≤ theta/2*b := by
  rcases (spread_nonneg r).eq_or_lt with hs|hs
  · exact h.zero hs.symm (Or.inr (by linarith))
  rcases lt_or_ge (spread r) 4 with hu|hu
  · exact ((h.positive hr hs hu).trans (loss_small hs.le hu)).trans (by
      linarith only [mul_le_mul_of_nonneg_left hb theta_pos.le])
  · exact (h.large_nonpos hu).trans (mul_nonneg (by have := theta_pos; positivity) (by linarith))

theorem fine (hr : Peak r) (hb : Step b) {m : ℝ} (hm : 0 ≤ m)
    (hc : 0 < spread r → spread r < 4 → 1 ≤ m ∧ (spread r < 1 → 2 ≤ m)) :
    deficit r g ≤ theta/2*b + loss 1*m := by
  have h₀ := mul_nonneg (show 0 ≤ theta/2 by linarith only [theta_pos]) hb.nn
  have h₁ := mul_nonneg loss_positive.le hm
  rcases (spread_nonneg r).eq_or_lt with hs|hs
  · exact (h.zero hs.symm hb).trans (le_add_of_nonneg_right h₁)
  rcases lt_or_ge (spread r) 4 with hu|hu
  · apply (h.positive hr hs hu).trans
    apply le_add_of_nonneg_of_le h₀
    rcases lt_or_ge (spread r) 1 with hl|hl
    · exact (loss_small hs.le hu).trans (twice_loss.trans (by
        linarith only [mul_le_mul_of_nonneg_left ((hc hs hu).2 hl) loss_positive.le]))
    · exact (loss_decreasing hl hu).trans (by
        linarith only [mul_le_mul_of_nonneg_left (hc hs hu).1 loss_positive.le])
  · exact (h.large_nonpos hu).trans (add_nonneg h₀ h₁)

end Gain
end
end Rudin.Distances.Local
