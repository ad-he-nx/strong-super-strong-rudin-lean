/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PrimeProfiles

@[expose] public section


/-! Beyond 2048 hits we retain six sign columns, with one additional
column for each subsequent factor of four in the number of hits. -/
namespace Rudin.SignData
open Real Signs

theorem blocks (m : ℕ) (hm : 2048 < m) :
    ∃ j : ℕ, 2048*4^j < m ∧ m ≤ 8192*4^j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 2048 < m
    · obtain ⟨j,hj,h'⟩ := ih h
      by_cases hl : m < 8192*4^j
      · exact ⟨j,by omega,hl⟩
      · exact ⟨j+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩
    · exact ⟨0,by norm_num; omega,by norm_num; omega⟩

private theorem scale_sq (j : ℕ) (y : ℝ) (hy : 8 ≤ y) :
    (y+1.4*j)^2 ≤ 2^j * y^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (2:ℝ) j,Nat.cast_succ]
    have h : 8 ≤ y+1.4*j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    nlinarith only [ih,h,sq_nonneg (y+1.4*j-8)]

variable {m Q H j : ℕ}

private theorem tail_block (d : SignData m Q H) (hm : 314 ≤ m) (hj : 12+j ≤ Q.primeFactors.card)
    (ht : (Q.primeFactors.card:ℝ) ≤ (m:ℝ)/2) {y M : ℝ} (hy : 8 ≤ y)
    (hw : 0 ≤ 19.3-(2*y-0.98)) (he : 64*1.65*y^2 < M*(19.3-(2*y-0.98)))
    (hm₁ : M*4^j ≤ (m:ℝ)) (hm₂ : log (m:ℝ) ≤ y+1.4*j) : False := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from d.positive)
  have hp : (314:ℝ) ≤ m := by exact_mod_cast hm
  have hspan := (log_span (by linarith : 0 < (m:ℝ)) (by linarith : 0 < (H:ℝ))
    (by exact_mod_cast d.span)).1
  have h₁ : 19.3-(2*y-0.98) ≤ 19.3+3.46*j-log (H:ℝ) := by
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hlow := mul_le_mul hm₁ h₁ hw (by positivity)
  have minY := log_min hp
  have htr := d.trace hm
  have hu : log (Q:ℝ) ≤ 1.65*log (m:ℝ)^2 := by
    by_cases hc : (15:ℝ) ≤ Q.primeFactors.card
    · exact htr.few_square ht hc
    · have hl := htr.few_linear ht (k:=8.2) (by norm_num) (by linarith)
      nlinarith
  have h₂ : log (Q:ℝ)-log (H:ℝ) ≤ 1.65*(2^j*y^2) := by
    have hu' := (pow_le_pow_left₀ (by linarith : 0 ≤ log (m:ℝ)) hm₂ 2).trans (scale_sq j y hy)
    linarith [log_nonneg hh]
  have hc := d.cutTail hj
  unfold Cut at hc
  have h₃ := (hlow.trans hc).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [pow_add,show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num] at h₃
  have h₄ := mul_lt_mul_of_pos_right he (by positivity : 0 < ((2:ℝ)^j)^2)
  linarith only [h₃,h₄]

theorem tail (d : SignData m Q H) (hm : 2048 < m)
    (ht : (Q.primeFactors.card:ℝ) ≤ (m:ℝ)/2) : False := by
  obtain ⟨j,hj,hj'⟩ := blocks m hm
  have ht' : 12+j ≤ Q.primeFactors.card := by
    by_contra! h
    have h₁ := d.count.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Q.primeFactors.card ≤ 11+j by omega))
    rw [pow_add] at h₁
    have h₂ := Nat.pow_le_pow_left (by decide : 2 ≤ 4) j
    omega
  have hlog (u : ℕ) (hu : m ≤ 2^u*4^j) :
      log (m:ℝ) ≤ u*0.693147181 + 1.4*j := by
    have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h := log_le_log hpos (by exact_mod_cast hu : (m:ℝ) ≤ 2^u*4^j)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,show (4:ℝ) = 2^2 by norm_num,
      log_pow] at h
    push_cast at h
    linarith only [h,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) u),
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) j),
      Nat.cast_nonneg (α:=ℝ) j]
  by_cases h : m ≤ 4096*4^j
  · have hh := hlog 12 h
    push_cast at hh
    exact d.tail_block (by omega) ht' ht (M:=2048) (y:=8.32) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast hj.le) (by linarith)
  · have hh := hlog 13 hj'
    push_cast at hh
    exact d.tail_block (by omega) ht' ht (M:=4096) (y:=9.02) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast (le_of_not_ge h)) (by linarith)

end Rudin.SignData
