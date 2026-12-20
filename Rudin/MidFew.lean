/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MidEight

@[expose] public section


namespace Rudin.SignData
open Finset Real Signs

variable {m Q H : ℕ}

private theorem cap_small (d : SignData m Q H) (hm : 153 ≤ m)
    {t k : ℝ} (ht : (Q.primeFactors.card:ℝ) ≤ t) (hk : 0 < k)
    (ht' : t < 152) (h : 152*t ≤ (152-t)*k^2) :
    log (Q:ℝ) ≤ k*log (2*H:ℝ) := by
  have hm' : (153:ℝ) ≤ m := by exact_mod_cast hm
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from d.positive)
  have hl := log_nonneg (by linarith : 1 ≤ 2*(H:ℝ))
  have h₁ : (Q.primeFactors.card:ℝ)*(m-1:ℝ) ≤ ((m:ℝ)-1-Q.primeFactors.card)*k^2 := by
    have hu := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ (m:ℝ)-1)
    have hv := mul_le_mul_of_nonneg_right ht (sq_nonneg k)
    have hw : t ≤ k^2 := by linarith only [h,mul_nonneg (show 0 ≤ t from (Nat.cast_nonneg _).trans ht) (sq_nonneg k)]
    linarith only [h,hu,hv,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hm')]
  have h₂ := d.rank.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  rw [mul_assoc,←mul_pow] at h₂
  have hh := le_of_mul_le_mul_left h₂ (by linarith)
  nlinarith only [hh,mul_nonneg hk.le hl]

private noncomputable def U (m : ℝ) := 9.09+(m-153)/76
private noncomputable def margin (m W k : ℝ) := m*(W-U m)-32*(k*(U m+0.694)-U m)

private theorem reject_small (d : SignData m Q H) (hm : 153 ≤ m) (hu : m ≤ 313)
    {W t k : ℝ} (hc : Cut m Q H 5 W) (ht : (Q.primeFactors.card:ℝ) ≤ t)
    (h : 0 < k ∧ t < 152 ∧ 152*t ≤ (152-t)*k^2 ∧
      0 < margin 153 W k ∧ 0 < margin 313 W k) : False := by
  obtain ⟨hk,ht',ht'',h₁,h₂⟩ := h
  have hl := d.cap_small hm ht hk ht' ht''
  rw [log_mul (by norm_num) (by exact_mod_cast d.positive.ne')] at hl
  have hm' : (153:ℝ) ≤ m := by exact_mod_cast hm
  have hu' : (m:ℝ) ≤ 313 := by exact_mod_cast hu
  have hb : log (H:ℝ) ≤ U m := d.tangent hm
  have h₃ : 0 < margin m W k := by
    unfold margin U at *
    rcases hm'.eq_or_lt with he|he
    · rwa [←he]
    linarith only [mul_nonneg (sub_nonneg.mpr hu') h₁.le,
      mul_pos (sub_pos.mpr he) h₂,mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hu')]
  unfold margin at h₃
  unfold Cut at hc
  linarith only [h₃,hl,hc,mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ m-32),
    mul_le_mul_of_nonneg_left hb hk.le, mul_le_mul_of_nonneg_left log_two_lt_d9.le hk.le,hk]

theorem mid_twenty (d : SignData m Q H) (hm : 153 ≤ m) (hu : m ≤ 313) :
    21 ≤ Q.primeFactors.card := by
  by_contra! h
  by_cases h₁ : Q.primeFactors.card ≤ 9
  · exact d.reject_small hm hu (d.cut9 (d.mid_nine hm)) (t:=9) (k:=3.1)
      (by exact_mod_cast h₁) (by norm_num [margin,U])
  by_cases h₂ : Q.primeFactors.card ≤ 11
  · exact d.reject_small hm hu (d.cut10 (by omega)) (t:=11) (k:=3.45)
      (by exact_mod_cast h₂) (by norm_num [margin,U])
  by_cases h₃ : Q.primeFactors.card ≤ 14
  · exact d.reject_small hm hu (d.cut12 (by omega)) (t:=14) (k:=3.93)
      (by exact_mod_cast h₃) (by norm_num [margin,U])
  exact d.reject_small hm hu (d.cut15 (by omega)) (t:=20) (k:=4.8)
    (by exact_mod_cast (show Q.primeFactors.card ≤ 20 by omega)) (by norm_num [margin,U])

end Rudin.SignData
