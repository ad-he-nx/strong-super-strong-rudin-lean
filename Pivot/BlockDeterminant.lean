module

public import Pivot.BlockInventory
public import Pivot.WindowDeterminant
public import Pivot.BlockBound

@[expose] public section

/-! Lower bound contradicting the single-block upper bound from 402 hits. -/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

theorem long_count {K : ℕ} (hk : 0 < K) :
    Real.log (K:ℝ) ≤ 6 + ((K:ℝ)-402)/402 := by
  have h := tangent (by positivity : 0 < (K:ℝ)) (by norm_num : (0:ℝ) < 402)
  have h6 : Real.log 402 ≤ 6 := by beal_num
  linarith only [h,h6]

theorem long_width {K : ℕ} (hk : 0 < K) :
    Real.log (Y K) ≤ 11.307 + ((K:ℝ)-402)/201 := by
  have pos : 0 < Y K := by unfold Y; positivity
  have h := Real.log_le_log (by positivity : 0 < 2*Y K)
    (show 2*Y K ≤ (K:ℝ)^2 by unfold Y; nlinarith only [sq_nonneg (K:ℝ)])
  rw [Real.log_mul (by norm_num) pos.ne',Real.log_pow,Nat.cast_ofNat] at h
  linarith only [h,long_count hk,two_le]

theorem long_floor {K : ℕ} {S : Finset ℕ} (lo : 402 ≤ K) (hi : K ≤ 1999)
    (size : S.card+15=K) (ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    4780 + 2*((K:ℝ)-402) ≤ ((K:ℝ)-1)/(K:ℝ) * U K S := by
  have pos : 0 < K := by omega
  have large : (402:ℝ) ≤ K := by exact_mod_cast lo
  have small : (K:ℝ) ≤ 1999 := by exact_mod_cast hi
  have k0 : 0 < (K:ℝ) := by positivity
  have gap := sub_nonneg.mpr large
  have loss : (K:ℝ)*Real.log (K:ℝ) ≤ (K:ℝ)*6 + 1999*((K:ℝ)-402)/402 := by
    linarith only [mul_le_mul_of_nonneg_left (long_count pos) k0.le,
      mul_le_mul_of_nonneg_right small gap]
  have bound : 4800 + 12*((K:ℝ)-402) ≤ U K S := by
    unfold U
    linarith only [loss,large,long_width pos,large_price lo size ps]
  have factor : (401:ℝ)/402 ≤ ((K:ℝ)-1)/(K:ℝ) := by
    rw [le_div_iff₀ k0]
    linarith only [large]
  have posU : 0 ≤ 4800 + 12*((K:ℝ)-402) := by linarith only [large]
  have posF : 0 ≤ ((K:ℝ)-1)/(K:ℝ) := (show (0:ℝ) ≤ 401/402 by norm_num).trans factor
  exact (show 4780 + 2*((K:ℝ)-402) ≤ 401/402*(4800 + 12*((K:ℝ)-402)) by
    linarith only [large]).trans (mul_le_mul factor bound posU posF)

end RudinWindow
