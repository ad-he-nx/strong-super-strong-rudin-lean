/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


namespace Rudin.Signs
open Real

theorem log_cap {n a b : ℕ} {x : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hp : n^b ≤ 2^a) (hx : (a:ℝ)*0.693147181 ≤ b*x) : log (n:ℝ) ≤ x := by
  have hh := log_le_log (by positivity : 0 < (n:ℝ)^b) (by exact_mod_cast hp : (n:ℝ)^b ≤ 2^a)
  rw [log_pow,log_pow] at hh
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0:ℝ) < b)
  linarith only [hh,hx,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) a)]

theorem log_floor {n d a b : ℕ} {x : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hp : 2^a * d^b ≤ n^b) (hx : b*x ≤ (a:ℝ)*0.693147180) :
    x ≤ log (n:ℝ)-log (d:ℝ) := by
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^a * (d:ℝ)^b)
    (by exact_mod_cast hp : (2:ℝ)^a * (d:ℝ)^b ≤ (n:ℝ)^b)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hh
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0:ℝ) < b)
  linarith only [hh,hx,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) a)]

theorem log_314 : log 314 ≤ 5.75 := by
  simpa only [Nat.cast_ofNat] using log_cap (n:=314) (a:=365) (b:=44)
    (x:=5.75) (by decide) (by decide) (by decide +kernel) (by norm_num)

theorem log_560 : log 560 ≤ 6.34 := by
  simpa only [Nat.cast_ofNat] using log_cap (n:=560) (a:=64) (b:=7)
    (x:=6.34) (by decide) (by decide) (by decide) (by norm_num)

theorem log_min {m : ℝ} (h : 314 ≤ m) : 5 ≤ log m := by
  have hh := log_le_log (by norm_num : (0:ℝ) < 2^8) (by linarith : 2^8 ≤ m)
  rw [log_pow] at hh
  norm_num at hh
  linarith [log_two_gt_d9]

theorem log_sq_window {m : ℝ} (h : 314 ≤ m) : (log m)^2 ≤ 0.106*m := by
  have hm : 0 < m := by linarith
  let z := √(m/314)
  have he : z^2 = m/314 := sq_sqrt (by positivity)
  have hz : 0 < z := by unfold z; positivity
  have h1 : 1 ≤ z := by nlinarith
  have hl := log_le_sub_one_of_pos hz
  have hw : log m = log 314 + 2*log z := by
    have hh := log_pow z 2
    rw [he,log_div hm.ne' (by norm_num)] at hh
    push_cast at hh
    linarith
  have hu : log m ≤ 5.75*z := by linarith [log_314]
  have h₀ : 0 ≤ log m := log_nonneg (by linarith)
  have hh := pow_le_pow_left₀ h₀ hu 2
  linarith

theorem log_span {m H : ℝ} (hm : 0 < m) (hh : 0 < H) (hw : 8*H < 3*m^2) :
    log H ≤ 2*log m-0.98 ∧ log (2*H) ≤ 2*log m := by
  have h := log_le_log (by positivity : 0 < (2:ℝ)^3*H)
    (by linarith : 2^3*H ≤ 3*m^2)
  rw [log_mul (by positivity) hh.ne',log_mul (by norm_num) (by positivity),log_pow,log_pow] at h
  push_cast at h
  rw [log_mul (by norm_num) hh.ne']
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

theorem log_width_bound {m D : ℝ} (hm : 314 ≤ m) (hd : 0 < D)
    (hw : 4*D ≤ 7*m+3) : 273.575 * log D + 241.89 ≤ (m-314)+1980 := by
  have hl := log_le_sub_one_of_pos (by positivity : 0 < D/560)
  rw [log_div hd.ne' (by norm_num)] at hl
  linarith [log_560]

end Rudin.Signs
