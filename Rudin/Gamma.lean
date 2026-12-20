/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LogCert
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


/-! A short lower bound for Euler's constant. The trapezoid correction
allows just 32 harmonic terms. -/
namespace Rudin.Profile
open Real Filter
noncomputable section

theorem trapezoid {x : ℝ} (hx : 0 < x) :
    log (x+1)-log x ≤ (1/x+1/(x+1))/2 := by
  let t := 1/(2*x+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).mpr (by linarith)
  have he : (1+t)/(1-t) = (x+1)/x := by
    rw [div_eq_div_iff (by linarith) hx.ne']
    unfold t
    field_simp
    ring
  have hh : t/(1-t^2) = (1/x+1/(x+1))/4 := by
    rw [div_eq_div_iff (by nlinarith : 1-t^2 ≠ 0) (by norm_num)]
    unfold t
    field_simp
    ring
  have hl := log_div_le_sum_range_add ht.le ht' 0
  rw [he,log_div (by positivity) hx.ne'] at hl
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,mul_zero,pow_one,hh] at hl
  linarith only [hl]

def corrected (n : ℕ) : ℝ := harmonic n - log n - 1/(2*n)

theorem corrected_le {n : ℕ} (hn : 0 < n) : corrected n ≤ corrected (n+1) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he := trapezoid hp
  rw [corrected,corrected,harmonic_succ]
  push_cast
  rw [show (1:ℝ)/(2*n) = 1/(n:ℝ)/2 by field_simp, show (1:ℝ)/(2*(n+1)) = 1/(n+1:ℝ)/2 by field_simp,
    ←one_div (n+1:ℝ)]
  linarith

theorem gamma_low {n : ℕ} (hn : 0 < n) : corrected n ≤ eulerMascheroniConstant := by
  apply ge_of_tendsto tendsto_harmonic_sub_log
  filter_upwards [eventually_ge_atTop n] with m hm
  have hh : corrected n ≤ corrected m := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (corrected_le (hn.trans_le hm))
  exact hh.trans (sub_le_self _ (by positivity))

theorem gamma : 0.577134 ≤ eulerMascheroniConstant := by
  apply le_trans _ (gamma_low (by decide : 0 < 32))
  rw [corrected]
  norm_num
  have hl := log_pow 2 5
  norm_num at hl
  linarith only [hl,log_two_lt_d9]

theorem gamma_pi : 2.415 ≤ eulerMascheroniConstant + log (2*π) := by
  have hh := pi_log.1.trans (log_le_log (by norm_num : (0:ℝ) < 392699/62500)
    (by linarith only [pi_gt_d6] : (392699:ℝ)/62500 ≤ 2*π))
  linarith only [hh,gamma]

end
end Rudin.Profile
