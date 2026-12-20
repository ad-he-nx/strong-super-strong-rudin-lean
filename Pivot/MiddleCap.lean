module

public import Pivot.MiddleTail

@[expose] public section

/-! The four small cases with s = 9,10 require an independent cap
on the adjusted step before applying the projection test. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinWindow

theorem prefix_price {k b : ℝ} (pos : 0<k) (upper : k≤b) :
    logWindow k ≤ logWindow b := by
  unfold logWindow
  apply Real.log_le_log (by positivity)
  linarith only [pow_le_pow_left₀ pos.le upper 2]

theorem cap_scalar {k s W a b c r B : ℝ}
    (kl : 22 ≤ k) (kh : k≤32) (lower : a≤k) (upper : k≤b)
    (pos : 0≤s) (top : s≤10) (cp : 0≤c)
    (price : logWindow b ≤ B)
    (slope : s ≤ r) (base : s*(a-1) ≤ r*(a-1-s)) (bd : 31/32*r*B^2 ≤ c^2)
    (cen : k*(k-1-s)*W^2 ≤ s*(k-1)^2*(logWindow k)^2) : W ≤ c := by
  have pk : 0 < k := by linarith only [kl]
  have one : 0 ≤ k-1 := by linarith only [kl]
  have gap : 0 < k-1-s := by linarith only [kl,top]
  have size : k-1 ≤ 31/32*k := by linarith only [kh]
  have frac : s*(k-1) ≤ r*(k-1-s) := by
    linarith only [base,mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr slope)]
  have logs := pow_le_pow_left₀ (logWindow_pos kl) ((prefix_price pk upper).trans price) 2
  have out : W^2 ≤ c^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos pk gap)
    linarith only [cen,
      mul_le_mul_of_nonneg_left logs (mul_nonneg pos (sq_nonneg (k-1))),
      mul_le_mul_of_nonneg_right frac (mul_nonneg one (sq_nonneg B)),
      mul_le_mul_of_nonneg_right size
        (mul_nonneg (mul_nonneg (pos.trans slope) gap.le) (sq_nonneg B)),
      mul_le_mul_of_nonneg_left bd (mul_nonneg pk.le gap.le)]
  by_contra! above
  have diff := mul_pos (sub_pos.mpr above) (show 0<W+c by linarith only [above,cp])
  linarith only [diff,out]

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

include r

theorem cap9 (upper : K≤32) (count : R.primeFactors.card=9) :
    Real.log (R:ℝ) ≤ Real.log ((73000000000:ℕ):ℝ) := by
  apply le_trans _ (low_log 73000000000 12 433 (c:=25) (by decide) (by decide +kernel) (by norm_num))
  have cen := r.full_bound
  rw [count,Nat.cast_ofNat] at cen
  have kl : (22:ℝ) ≤ K := by exact_mod_cast r.many
  have kh : (K:ℝ) ≤ 32 := by exact_mod_cast upper
  by_cases low : K≤26
  · exact cap_scalar (s:=9) (r:=16) kl kh kl (by exact_mod_cast low : (K:ℝ) ≤ 26)
      (by norm_num) (by norm_num) (by norm_num) width26 (by norm_num) (by norm_num)
      (by norm_num) cen
  · exact cap_scalar (s:=9) (r:=14) kl kh
      (by exact_mod_cast (show 27≤K by omega) : (27:ℝ) ≤ K) kh
      (by norm_num) (by norm_num) (by norm_num) width32 (by norm_num) (by norm_num)
      (by norm_num) cen

theorem cap10 (upper : K≤32) (count : R.primeFactors.card=10) :
    Real.log (R:ℝ) ≤ Real.log ((540000000000:ℕ):ℝ) := by
  apply le_trans _ (low_log 540000000000 22 857 (c:=27) (by decide) (by decide +kernel) (by norm_num))
  have cen := r.full_bound
  rw [count,Nat.cast_ofNat] at cen
  have kl : (22:ℝ) ≤ K := by exact_mod_cast r.many
  have kh : (K:ℝ) ≤ 32 := by exact_mod_cast upper
  by_cases low : K≤26
  · exact cap_scalar (s:=10) (r:=19.2) kl kh kl (by exact_mod_cast low : (K:ℝ) ≤ 26)
      (by norm_num) (by norm_num) (by norm_num) width26 (by norm_num) (by norm_num)
      (by norm_num) cen
  · exact cap_scalar (s:=10) (r:=16.5) kl kh
      (by exact_mod_cast (show 27≤K by omega) : (27:ℝ) ≤ K) kh
      (by norm_num) (by norm_num) (by norm_num) width32 (by norm_num) (by norm_num)
      (by norm_num) cen

end Marks
end RudinMiddle
