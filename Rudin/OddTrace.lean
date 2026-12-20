/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SignData

@[expose] public section


/-! A five-row sign matrix has no balanced column. The resulting
strict trace estimate controls the borderline case of four columns. -/
namespace Rudin.Signs
open Finset Real
noncomputable section
variable {P : Finset ℕ} {w : ℕ → ℝ} {u : Bits} {L c U : ℝ}

theorem odd_column (u : Bits) (p : ℕ) :
    (1:ℝ) ≤ (∑ i ∈ range 5, sgn u i p)^2 := by
  simp only [sum_range_succ,sum_range_zero,sgn]
  split_ifs <;> norm_num

theorem Bounds.five (h : Bounds (range 5) P w u L c U) :
    125 * (∑ p ∈ P, w p^2) ≤ 29*L^2 + 100*U^2 := by
  let F (i j : ℕ) := gram P w u i j ^ 2 + 2*(c-U)*gram P w u i j
  have hd (i : ℕ) (_ : i ∈ range 5) : F i i = L^2 + 2*(c-U)*L := by
    unfold F; rw [diag,h.sum]
  have ho (i : ℕ) (hi : i ∈ range 5) (j : ℕ) (hj : j ∈ range 5) (hne : i ≠ j) :
      F i j ≤ U^2-(c-U)^2 := by
    unfold F
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h.lower i hi j hj hne))
      (sub_nonneg.mpr (h.upper i hi j hj hne))]
  have hh := sum_pairs hd ho
  unfold F at hh
  simp_rw [sum_add_distrib,← mul_sum] at hh
  have h₁ : L ≤ ∑ i ∈ range 5, ∑ j ∈ range 5, gram P w u i j := by
    rw [totals,←h.sum]
    exact sum_le_sum fun p hp => le_mul_of_one_le_right (h.wt p hp) (odd_column u p)
  have h₂ := second (range 5) h.wt u
  norm_num only [card_range,Nat.cast_ofNat] at hh h₂
  linarith only [hh,h₂,mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr h.wide)),sq_nonneg (5*(c-U)-L)]

theorem Bounds.four_small (h : Bounds (range 5) P w u L c U)
    (hu : U^2 ≤ 100) {T : Finset ℕ} (ht : T ⊆ P) (hs : T.card ≤ 4)
    (hl : L ≤ (∑ p ∈ T, w p)+1) : L < 100 := by
  by_contra! hL
  have hc : (∑ p ∈ T, w p)^2 ≤ (T.card:ℝ)*(∑ p ∈ T, w p^2) := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul T (r:=w) (f:=fun _ => (1:ℝ))
      (g:=fun p => w p^2) (fun _ _ => le_rfl.trans zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun p => w p^2) ht
    (fun p _ _ => sq_nonneg _)
  have h₀ : ∑ p ∈ T, w p^2 ≥ 0 := sum_nonneg fun p _ => sq_nonneg _
  have h₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (T.card:ℝ) ≤ 4) h₀
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ L-1)
    (by linarith : L-1 ≤ ∑ p ∈ T, w p) 2
  nlinarith only [h.five,hu,hc,hm,h₂,h₃,hL,sq_nonneg (L-100)]

end
end Rudin.Signs
