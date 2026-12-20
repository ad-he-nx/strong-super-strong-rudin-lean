module

public import Pivot.BlockEven

@[expose] public section

/-!
Support the weighted product of the two sets of gaps by tangents at
the pattern 0, 1/8, 3/8, 4/5, 1, with the penultimate pivot.
-/
set_option autoImplicit false
noncomputable section
open Real
namespace RudinPivot.Block

theorem log_tangent {x L r c : ℝ} (hx : 0 < x) (hl : 0 < L)
    (hr : 0 < r) (le : log r ≤ c) :
    log x ≤ log L + c + (x * L⁻¹) / r - 1 := by
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hx (inv_pos.mpr hl)) hr)
  rw [log_div (mul_pos hx (inv_pos.mpr hl)).ne' hr.ne',log_mul hx.ne' (inv_pos.mpr hl).ne',
    log_inv] at h
  linarith only [le,h]

theorem pattern (a b c d L : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (size : a + b + c + d = L) :
    1.011595 * (log (a+b+c) + log (b+c) + log c + log d) +
      (log a + log (c+d) + (log (a+b) + log (b+c+d)) + (log L + log b))/2 ≤
        7.04638 * log L - 5.50 := by
  have hl : 0 < L := by rw [← size]; positivity
  have h₁ := log_tangent (by positivity : 0 < a+b+c) hl (by norm_num : (0:ℝ)<0.8)
    (by beal_num : log 0.8 ≤ -0.223)
  have h₂ := log_tangent (by positivity : 0 < b+c) hl (by norm_num : (0:ℝ)<0.675)
    (by beal_num : log 0.675 ≤ -0.393)
  have h₃ := log_tangent hc hl (by norm_num : (0:ℝ)<0.425)
    (by beal_num : log 0.425 ≤ -0.855)
  have h₄ := log_tangent hd hl (by norm_num : (0:ℝ)<0.2)
    (by beal_num : log 0.2 ≤ -1.609)
  have h₅ := log_tangent ha hl (by norm_num : (0:ℝ)<0.125)
    (by beal_num : log 0.125 ≤ -2.079)
  have h₆ := log_tangent (by positivity : 0 < c+d) hl (by norm_num : (0:ℝ)<0.625)
    (by beal_num : log 0.625 ≤ -0.470)
  have h₇ := log_tangent (by positivity : 0 < a+b) hl (by norm_num : (0:ℝ)<0.375)
    (by beal_num : log 0.375 ≤ -0.980)
  have h₈ := log_tangent (by positivity : 0 < b+c+d) hl (by norm_num : (0:ℝ)<0.875)
    (by beal_num : log 0.875 ≤ -0.133)
  have h₉ := log_tangent hb hl (by norm_num : (0:ℝ)<0.25)
    (by beal_num : log 0.25 ≤ -1.386)
  have tot : (a+b+c+d)*L⁻¹ = 1 := by rw [size,mul_inv_cancel₀ hl.ne']
  have p := (inv_pos.mpr hl).le
  norm_num [add_mul] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ tot
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,tot,
    mul_nonneg ha.le p,mul_nonneg hb.le p,mul_nonneg hc.le p,mul_nonneg hd.le p]

end RudinPivot.Block
