module

public import Pivot.MiddleLog

@[expose] public section

/-! The centered bound for s prime divisors implies s ≥ K−7 once
s ≥ 20 (or 30 in the upper part) and log R ≥ s log s. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinWindow

theorem reduce_center {k s W B : ℝ} (kl : 220 ≤ k) (sl : 20 ≤ s)
    (gap : s ≤ k-8) (low : s*Real.log s ≤ W)
    (cen : k*(k-1-s)*W^2 ≤ s*(k-1)^2*B^2) :
    s*(k-1-s)*(Real.log s)^2 ≤ (k-1)*B^2 := by
  have ps : 0 < s := by linarith only [sl]
  have f : 0 < k-1 := by linarith only [kl]
  have g : 0 ≤ k-1-s := by linarith only [gap]
  have v := pow_le_pow_left₀ (mul_nonneg ps.le (Real.log_nonneg
    (by linarith only [sl] : 1 ≤ s))) low 2
  apply le_of_mul_le_mul_left _ (mul_pos ps f)
  linarith only [cen,mul_le_mul_of_nonneg_left v (mul_nonneg f.le g),
    mul_nonneg g (sq_nonneg W)]

theorem clash {k s B d r : ℝ} (kl : 220 ≤ k) (sl : 20 ≤ s)
    (bn : 0 ≤ B) (raw : s*(k-1-s)*(Real.log s)^2 ≤ (k-1)*B^2)
    (left : d*(k-1) ≤ s*(k-1-s)) (right : B ≤ r*Real.log s)
    (scale : r^2 < d) : False := by
  have gap : 0 < k-1 := by linarith only [kl]
  have pos := Real.log_pos (by linarith only [sl] : 1 < s)
  linarith only [raw,mul_le_mul_of_nonneg_right left (sq_nonneg (Real.log s)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bn right 2) gap.le,
    mul_lt_mul_of_pos_right scale (mul_pos gap (pow_pos pos 2))]

theorem log_rank {k : ℝ} (kl : 220 ≤ k) : 5.3 ≤ Real.log k := by
  have a : 5.3 ≤ Real.log (220:ℝ) := by
    simpa using low_log 220 3 23 (c:=5.3) (by decide) (by decide +kernel) (by norm_num)
  exact a.trans (Real.log_le_log (by norm_num) kl)

theorem gap_of_support {k s B W : ℝ} (kl : 220 ≤ k) (sl : 20 ≤ s)
    (bn : 0 ≤ B) (bk : B ≤ 2*Real.log k) (b1 : B ≤ 15)
    (b2 : s < 30 → B ≤ 12.2) (low : s*Real.log s ≤ W)
    (cen : k*(k-1-s)*W^2 ≤ s*(k-1)^2*B^2) : k-8 < s := by
  by_contra! gap
  have raw := reduce_center kl sl gap low cen
  by_cases high : k/3 ≤ s
  · apply clash (d:=6.5) (r:=2.54) kl sl bn raw
    · linarith only [kl,mul_nonneg (show 0≤s-7 by linarith only [kl,high])
        (show 0≤k-8-s by linarith only [gap])]
    · have three : Real.log (3:ℝ) ≤ 1.1 := by
        simpa using high_log 3 41 65 (c:=1.1) (by decide) (by decide)
          (by decide +kernel) (by norm_num)
      have kp : 0 < k := by linarith only [kl]
      have l := Real.log_le_log (by positivity) high
      rw [Real.log_div kp.ne' (by norm_num)] at l
      linarith only [l,three,log_rank kl,bk]
    · norm_num
  by_cases mid : 30 ≤ s
  · apply clash (d:=19.8) (r:=4.43) kl sl bn raw
    · have g : 0 ≤ k-1-s := by linarith only [gap]
      linarith only [kl,high,mul_nonneg (sub_nonneg.mpr mid) g]
    · have thin : 3.39 ≤ Real.log (30:ℝ) := by
        simpa using low_log 30 10 49 (c:=3.39) (by decide) (by decide +kernel) (by norm_num)
      linarith only [b1,thin,Real.log_le_log (by norm_num) mid]
    · norm_num
  apply clash (d:=17.2) (r:=4.13) kl sl bn raw
  · have g : 0 ≤ k-1-s := by linarith only [gap]
    linarith only [kl,mid,mul_nonneg (sub_nonneg.mpr sl) g]
  · have thin : 2.96 ≤ Real.log (20:ℝ) := by
      simpa using low_log 20 7 30 (c:=2.96) (by decide) (by decide +kernel) (by norm_num)
    linarith only [b2 (lt_of_not_ge mid),thin,Real.log_le_log (by norm_num) sl]
  · norm_num

theorem pay {k s W : ℝ} (kl : 220 ≤ k) (gap : k-7 ≤ s)
    (low : s*Real.log s ≤ W) : 0.96*k*Real.log k < W := by
  have pos : 0 < s := by linarith only [kl,gap]
  have step := mul_le_mul_of_nonneg_left
    (RudinWindow.tangent (show 0<k by linarith only [kl]) pos) pos.le
  rw [mul_add,mul_sub,mul_div_cancel₀ _ pos.ne'] at step
  have lk := log_rank kl
  linarith only [kl,gap,low,step,lk,
    mul_le_mul_of_nonneg_right gap (show 0 ≤ Real.log k by linarith only [lk]),
    mul_nonneg (sub_nonneg.mpr kl) (sub_nonneg.mpr lk)]

end RudinMiddle
