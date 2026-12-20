module

public import Pivot.MiddleCenter

@[expose] public section

/-! Real logarithm bounds with small integer power certificates. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinWindow

theorem low_log (p d n : ℕ) {c : ℝ} (hd : 0 < d)
    (test : 2^n ≤ p^d) (cert : c*(d:ℝ) ≤ n*0.69314718) :
    c ≤ Real.log (p:ℝ) := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<2^n)
    (show (2:ℝ)^n ≤ (p:ℝ)^d by exact_mod_cast test)
  rw [Real.log_pow,Real.log_pow] at h
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hd : (0:ℝ) < d)
  linarith only [h,cert,mul_le_mul_of_nonneg_left
    (show (0.69314718:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem high_log (p d n : ℕ) {c : ℝ} (hp : 0 < p) (hd : 0 < d)
    (test : p^d ≤ 2^n) (cert : (n:ℝ)*0.69314719 ≤ c*d) :
    Real.log (p:ℝ) ≤ c := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<(p:ℝ)^d)
    (show (p:ℝ)^d ≤ (2:ℝ)^n by exact_mod_cast test)
  rw [Real.log_pow,Real.log_pow] at h
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hd : (0:ℝ) < d)
  linarith only [h,cert,mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ (0.69314719:ℝ) by linarith only [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem fee_nonneg {K : ℕ} (lo : 22 ≤ K) : 0 ≤ Real.log (2*Y K) := by
  apply Real.log_nonneg
  have k : (22:ℝ)≤K := by exact_mod_cast lo
  unfold Y
  nlinarith only [k]

theorem fee_le {K b p : ℕ} {c : ℝ} (lo : 0<K) (hi : K≤b)
    (bd : 3*b^2≤4*p) (price : Real.log (p:ℝ) ≤ c) :
    Real.log (2*Y K) ≤ c := by
  have q : 3*(K:ℝ)^2 ≤ 4*p := by
    exact_mod_cast (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hi 2)).trans bd
  unfold Y
  exact (Real.log_le_log (by positivity) (show 2*(3*(K:ℝ)^2/8) ≤ p by
    linarith only [q])).trans price

end RudinMiddle
