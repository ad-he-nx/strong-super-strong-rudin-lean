module

public import Pivot.WindowHypotheses

@[expose] public section

/-!
Scalar comparison for the corrected averaged pivot bound. This is a
formal substitute for the interval and derivative comparisons, leaving
the geometric and prime estimates themselves as hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinPivotTransfer

def Y (K : ℕ) : ℝ := 3*(K:ℝ)^2/8
def T (K : ℕ) : ℝ := Y K / ((K:ℝ)-5)
def avg (K : ℕ) : ℝ :=
  4*Real.log (T K)+0.35*Real.log 9+2.020+7*Real.log 2+Real.log (Y K)/((K:ℝ)-5)

/-- PS3 restricted only in the count. Marks can start anywhere below Y. -/
def PS3 : Prop :=
  ∀ K q a : ℕ, 13 ≤ K → K ≤ 1999 → 0 < q → 0 < a → q.Coprime a →
    ∀ n : Fin K → ℕ, StrictMono n → (∀ i, 8*n i < 3*K^2) → OddHits q a n →
    0.011595*Real.log (q:ℝ) ≤ avg K

theorem tangent {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    Real.log x ≤ Real.log b + (x / b - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hb)
  rw [Real.log_div hx.ne' hb.ne'] at h
  linarith only [h]

theorem two_le : (0.693:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
theorem two_ge : Real.log 2 ≤ (0.694:ℝ) := by linarith only [Real.log_two_lt_d9]
theorem nine_upper : Real.log 9 ≤ (2.207:ℝ) := by
  have h := log_cap 3 (by norm_num : (0:ℝ) < 9) (t:=1/8) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem count_upper {K : ℕ} (hk : 0 < K) :
    Real.log (K:ℝ) ≤ 5.412 + ((K:ℝ)-220)/256 := by
  have h := tangent (by positivity : 0 < (K:ℝ)) (by norm_num : (0:ℝ) < 2^8)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith only [h,two_ge]

theorem width_upper {K : ℕ} (hk : 0 < K) :
    Real.log (Y K) ≤ 10.14 + ((K:ℝ)-220)/128 := by
  have pos : 0 < Y K := by unfold Y; positivity
  have h := Real.log_le_log (by positivity : 0 < 2*Y K)
    (show 2*Y K ≤ (K:ℝ)^2 by unfold Y; nlinarith only [sq_nonneg (K:ℝ)])
  rw [Real.log_mul (by norm_num) pos.ne',Real.log_pow,Nat.cast_ofNat] at h
  linarith only [h,count_upper hk,two_le]

theorem tangent_220 {K : ℕ} (lo : 13 ≤ K) :
    Real.log (T K) ≤ 4.437 + (T K / (18150/215) - 1) := by
  have large : (13:ℝ) ≤ K := by exact_mod_cast lo
  have gap : (0:ℝ) < (K:ℝ)-5 := by linarith only [large]
  have hk : 0 < K := by omega
  have pos : 0 < T K := div_pos (by unfold Y; positivity) gap
  have h := Real.log_le_log (by norm_num : (0:ℝ) < (18150/215)^5)
    (show ((18150:ℝ)/215)^5 ≤ 2^32 by norm_num)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  linarith only [h,tangent pos (by norm_num : (0:ℝ) < 18150/215),Real.log_two_lt_d9]

/-- Identity for the loss relative to T 220, after clearing K−5. -/
theorem relative {K : ℕ} (lo : 13 ≤ K) :
    (T K / (18150/215) - 1) * ((K:ℝ)-5) =
    ((K:ℝ)-220) * (215*(K:ℝ)-1100) / 48400 := by
  have large : (13:ℝ) ≤ K := by exact_mod_cast lo
  have gap : (K:ℝ)-5 ≠ 0 := by linarith only [large]
  unfold T Y
  field_simp
  ring

theorem before {K : ℕ} (lo : 13 ≤ K) (hi : K ≤ 220) :
    avg K < 0.011595 * 2195 := by
  have large : (13:ℝ) ≤ K := by exact_mod_cast lo
  have small : (K:ℝ) ≤ 220 := by exact_mod_cast hi
  have gap : 0 < (K:ℝ)-5 := by linarith only [large]
  have loss := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr large)
  have pair : 4*Real.log (T K) + Real.log (Y K)/((K:ℝ)-5) ≤
      4*4.437 + 10.14/215 := by
    apply (mul_le_mul_iff_left₀ gap).mp
    rw [add_mul,div_mul_cancel₀ _ gap.ne']
    have toy := mul_le_mul_of_nonneg_right (tangent_220 lo) gap.le
    rw [add_mul,relative lo] at toy
    linarith only [toy,loss,small,width_upper (show 0<K by omega)]
  unfold avg
  linarith only [pair,two_ge,nine_upper]

theorem after {K : ℕ} (lo : 220 ≤ K) :
    avg K < 0.011595 * (2195 + 2*((K:ℝ)-220)) := by
  have large : (220:ℝ) ≤ K := by exact_mod_cast lo
  have first : 13 ≤ K := by omega
  have gap : 0 < (K:ℝ)-5 := by linarith only [large]
  have d := sub_nonneg.mpr large
  have mean : T K / (18150/215) - 1 ≤ ((K:ℝ)-220)/220 := by
    apply (mul_le_mul_iff_left₀ gap).mp
    rw [relative first]
    nlinarith only [large,sq_nonneg ((K:ℝ)-220)]
  have top : Real.log (Y K)/((K:ℝ)-5) ≤ (10.14 + ((K:ℝ)-220)/128)/215 := by
    apply (div_le_iff₀ gap).mpr
    have dg : (215:ℝ) ≤ (K:ℝ)-5 := by linarith only [large]
    have z : 0 ≤ (10.14 + ((K:ℝ)-220)/128)/215 := by positivity
    linarith only [width_upper (show 0<K by omega),mul_le_mul_of_nonneg_left dg z]
  unfold avg
  linarith only [large,tangent_220 first,mean,top,two_ge,nine_upper]

theorem PS3.sharp (h : PS3) : PS4 := by
  intro K q a lo hi hq ha cop n mono width hit
  have up := h K q a lo (by omega) hq ha cop n mono width hit
  linarith only [up,before lo hi]

end RudinWindow
