/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


/-! A two-case use of the trace inequality. Here Y is log m and L is
log Q. The two linear prime estimates hold uniformly in t. -/
namespace Rudin.Signs

structure Trace (m t L Y : ℝ) : Prop where
  size : 314 ≤ m
  count : 9 ≤ t
  logs : 0 ≤ Y
  window : Y^2 ≤ 0.106*m
  rank : (m-1-t)*L^2 ≤ 4*t*(m-1)*Y^2
  positive : 0 < L
  small : 15 ≤ t → 2.67*t ≤ L
  low : 26 ≤ t → 3.3*t ≤ L
  medium : 157 ≤ t → 5*t ≤ L
  high : 300 ≤ t → 6*t ≤ L
  final : 300 ≤ t → 0.693*(11*t-535) ≤ L

namespace Trace
variable {m t L Y : ℝ} (h : Trace m t L Y)
include h

theorem rough_rank : (m-1-t)*L^2 ≤ 0.424*t*m^2 := by
  have hm := h.size
  have ht := h.count
  apply h.rank.trans
  linarith only [mul_le_mul_of_nonneg_left h.window
    (mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ m)),
    mul_nonneg (by linarith : 0 ≤ t) (sq_nonneg Y)]

private theorem rough_gap {c : ℝ} (hL : c*t ≤ L) (hc : 0 ≤ c) :
    (m-1-t)*c^2*t ≤ 0.424*m^2 := by
  have ht : 0 < t := by linarith [h.count]
  rcases le_total (m-1-t) 0 with hneg|hpos
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg c)) ht.le) (by positivity)
  apply le_of_mul_le_mul_right _ ht
  have hh := pow_le_pow_left₀ (mul_nonneg hc ht.le) hL 2
  linarith only [mul_le_mul_of_nonneg_left hh hpos,h.rough_rank]

theorem many (ht : m/2 ≤ t) : 7*(m-314)+1984 ≤ L := by
  have hm := h.size
  have hmp : 0 < m := by linarith
  have h₁ : 0.96*m ≤ t := by
    by_contra! hlt
    have hh := h.rough_gap (h.medium (by linarith)) (by norm_num)
    have hgap : 0.036*m ≤ m-1-t := by linarith
    have hc := mul_le_mul hgap ht (by positivity) (by linarith)
    linarith only [hh,hc,sq_pos_of_pos hmp]
  have h₂ : 0.984*m ≤ t := by
    by_contra! hlt
    have hh := h.rough_gap (h.high (by linarith)) (by norm_num)
    have hgap : 0.0127*m ≤ m-1-t := by linarith
    have hc := mul_le_mul hgap h₁ (by positivity) (by linarith)
    linarith only [hh,hc,sq_pos_of_pos hmp]
  linarith [h.final (by linarith)]

theorem few (ht : t ≤ m/2) : L^2 ≤ 4.4*t*Y^2 := by
  have hm := h.size
  have hmp : 0 < m := by linarith
  have htp : 0 < t := by linarith [h.count]
  have h₁ : t ≤ m/12 := by
    by_contra! hlt
    have hh := h.rough_gap (h.low (by linarith)) (by norm_num)
    have hgap : 0.49*m ≤ m-1-t := by linarith
    have hc := mul_le_mul hgap hlt.le (by positivity) (by linarith)
    linarith only [hh,hc,sq_pos_of_pos hmp]
  apply le_of_mul_le_mul_left _ hmp
  have hgap : m ≤ 1.1*(m-1-t) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hgap (sq_nonneg L),h.rank,
    mul_nonneg htp.le (sq_nonneg Y)]

theorem few_linear (ht : t ≤ m/2) {k : ℝ} (hk : 0 ≤ k) (hkt : 4.4*t ≤ k^2) :
    L ≤ k*Y := by
  have hf := (h.few ht).trans (mul_le_mul_of_nonneg_right hkt (sq_nonneg Y))
  rw [← mul_pow] at hf
  nlinarith only [hf,mul_nonneg hk h.logs]

theorem few_square (ht : t ≤ m/2) (ht' : 15 ≤ t) : L ≤ 1.65*Y^2 := by
  apply le_of_mul_le_mul_left _ h.positive
  have hf := h.few ht
  linarith only [hf,mul_le_mul_of_nonneg_right (h.small ht') (sq_nonneg Y),
    mul_nonneg (by linarith : 0 ≤ t) (sq_nonneg Y)]

end Trace
end Rudin.Signs
