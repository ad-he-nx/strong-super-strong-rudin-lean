module

public import Pivot.MeanDefs

@[expose] public section

/-! Exact archimedean cost and its sign for the existing sixth-root lift. -/
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot

namespace RudinMean.Core

private lemma est_log {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : z ≤ x + y) :
    0 ≤ log (sqrt x + sqrt y) - (log x + log y + log z) / 6 := by
  have up : x + y ≤ (sqrt x + sqrt y)^2 := by
    nlinarith only [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le,
      mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
  have one (t : ℝ) (ht : 0 < t) (h : t ≤ x + y) :
      log t ≤ 2 * log (sqrt x + sqrt y) := by
    have e := log_le_log ht (h.trans up)
    rwa [Real.log_pow, Nat.cast_ofNat] at e
  linarith only [one x hx (le_add_of_nonneg_right hy.le),
    one y hy (le_add_of_nonneg_left hx.le), one z hz hs]

private lemma scaled {x y z a : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 ≤ a) (eq : a^6 = x^2 / (y*z)) :
    a * (x*y*z)^((1:ℝ)/6) = sqrt x := by
  apply (pow_left_inj₀ (by positivity) (sqrt_nonneg x) (by decide : (6:ℕ) ≠ 0)).mp
  rw [mul_pow,eq,← rpow_mul_natCast (by positivity : 0 ≤ x*y*z),
    show (1:ℝ)/6*(↑(6:ℕ):ℝ) = 1 by norm_num,Real.rpow_one,
    show sqrt x ^ 6 = (sqrt x ^ 2)^3 by ring,Real.sq_sqrt hx.le]
  field_simp

private lemma abstract_log {x y z a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ea : a^6 = x^2 / (y*z)) (eb : b^6 = y^2 / (x*z)) :
    log (a + b) = log (sqrt x + sqrt y) - (log x + log y + log z) / 6 := by
  have e := scaled hx hy hz ha ea
  have f := scaled hy hx hz hb eb
  rw [mul_comm y x] at f
  have eq : sqrt x + sqrt y = (a+b) * (x*y*z)^((1:ℝ)/6) := by
    rw [add_mul,e,f]
  have h : a+b ≠ 0 := left_ne_zero_of_mul
    (show (a+b) * (x*y*z)^((1:ℝ)/6) ≠ 0 by rw [← eq]; positivity)
  rw [eq,Real.log_mul h (by positivity),Real.log_rpow (by positivity),
    Real.log_mul (by positivity) hz.ne',Real.log_mul hx.ne' hy.ne']
  ring

lemma F_nonneg {z : Tri} (h : z.Good) (σ : Qbar →+* ℂ) : 0 ≤ F σ z := by
  apply est_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr h.hu))
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr h.hv))
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr h.ht))
  have e := eq_neg_of_add_eq_zero_left h.sum
  have t := norm_add_le (σ z.u) (σ z.v)
  rwa [← map_add, e, map_neg, norm_neg] at t

lemma lift_log {z : Tri} (h : z.Good) (r : z.Lift) (i : Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (r.a i)‖ + ‖σ r.b‖) = F σ z := by
  apply abstract_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr h.hu))
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr h.hv))
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr h.ht)) (norm_nonneg _) (norm_nonneg _)
  · rw [← norm_pow, ← map_pow, r.ha, map_div₀, map_pow, map_mul, norm_div,
      norm_pow, norm_mul]
  · rw [← norm_pow, ← map_pow, r.hb, map_div₀, map_neg, map_pow, map_mul, norm_div,
      norm_neg, norm_pow, norm_mul]

end RudinMean.Core
