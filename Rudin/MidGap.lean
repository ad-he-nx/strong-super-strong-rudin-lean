/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MidFew

@[expose] public section


namespace Rudin.SignData
open Finset Real Signs

variable {m Q H : ℕ}

private theorem tradeoff {g t L c X u a b : ℝ} (ht : a ≤ t) (hg : b ≤ g)
    (hc : c*t ≤ L) (hx : X ≤ u) (hp : 0 ≤ X)
    (hr : g*L^2 ≤ t*(t+g)*X^2)
    (hm : 0 < a ∧ 0 < b ∧ 0 < c ∧ (a+b)*u^2 < a*b*c^2) : False := by
  obtain ⟨ha,hb,hc',h⟩ := hm
  have ht' := ha.trans_le ht
  have hg' := hb.trans_le hg
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hc' ht').le hc 2) hg'.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hx 2)
    (show 0 ≤ t*(t+g) by positivity)
  have he : g*t*c^2 ≤ (t+g)*u^2 := by
    apply le_of_mul_le_mul_left _ ht'
    linarith only [h₁,h₂,hr]
  have hw : (t+g)*a*b ≤ (a+b)*g*t := by
    linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hb hg').le,
      mul_le_mul_of_nonneg_left hg (mul_pos ha ht').le]
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos ha hb).le,
    mul_le_mul_of_nonneg_right hw (sq_nonneg u),
    mul_lt_mul_of_pos_right h (mul_pos hg' ht')]

private theorem line {k e s : ℕ} (hQ : 0 < Q)
    (h : (tbl (2^k)).1 = s ∧ 2^e ≤ (tbl (2^k)).2) {y : ℝ}
    (hy : 0 ≤ y) (hle : y ≤ 0.693*((e:ℝ)+((Q.primeFactors.card:ℝ)-s)*k)) :
    y ≤ log (Q:ℝ) := by
  have hl := lower_total (by positivity : 0 < 2^k) hQ
  rw [h.1,Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  have hp := log_le_log (by positivity : (0:ℝ) < 2^e)
    (by exact_mod_cast h.2 : (2:ℝ)^e ≤ (tbl (2^k)).2)
  rw [log_pow] at hp
  have hpos : 0 ≤ (e:ℝ)+((Q.primeFactors.card:ℝ)-s)*k := by linarith
  linarith only [hl,hp,hle,mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9] :
    (0.693:ℝ) ≤ log 2) hpos]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem mid_rank (d : SignData m Q H) (hm : 153 ≤ m) (hu : m ≤ 313) :
    m ≤ Q.primeFactors.card + 4 := by
  by_contra! h
  have hlo : (21:ℝ) ≤ Q.primeFactors.card := by exact_mod_cast d.mid_twenty hm hu
  have hm' : (153:ℝ) ≤ m := by exact_mod_cast hm
  have hu' : (m:ℝ) ≤ 313 := by exact_mod_cast hu
  have ht : (Q.primeFactors.card:ℝ)+5 ≤ m := by
    exact_mod_cast (show Q.primeFactors.card+5 ≤ m by omega)
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from d.positive)
  have hq := d.positive.trans d.large
  have hb := (log_span (by linarith : 0 < (m:ℝ)) (by linarith : 0 < (H:ℝ))
    (by exact_mod_cast d.span)).2
  have hx : log (2*H:ℝ) ≤ 11.5 := by
    have := log_le_log (by linarith : 0 < (m:ℝ)) (by linarith : (m:ℝ) ≤ 314)
    linarith [log_314]
  have hp := log_nonneg (by linarith : 1 ≤ 2*(H:ℝ))
  have hr := d.rank
  rw [show (m:ℝ)-1 = Q.primeFactors.card+((m:ℝ)-1-Q.primeFactors.card) by ring] at hr
  rw [show (Q.primeFactors.card:ℝ)+((m:ℝ)-1-Q.primeFactors.card)-Q.primeFactors.card =
    (m:ℝ)-1-Q.primeFactors.card by ring] at hr
  by_cases h90 : (Q.primeFactors.card:ℝ) ≤ 90
  · have hc := line (k:=7) (e:=161) (s:=31) hq (by decide +kernel)
      (y:=3*Q.primeFactors.card) (by positivity) (by norm_num; linarith)
    exact tradeoff hlo (by linarith : (62:ℝ) ≤ m-1-Q.primeFactors.card) hc hx hp hr (by norm_num)
  by_cases h6 : (Q.primeFactors.card:ℝ)+7 ≤ m
  · have hc := line (k:=9) (e:=702) (s:=97) hq (by decide +kernel)
      (y:=4.9*Q.primeFactors.card) (by positivity) (by norm_num; linarith)
    exact tradeoff (by linarith : (90:ℝ) ≤ Q.primeFactors.card)
      (by linarith : (6:ℝ) ≤ m-1-Q.primeFactors.card) hc hx hp hr (by norm_num)
  have hl : (Q.primeFactors.card:ℝ)+6 ≥ m := by
    have hh : ¬ Q.primeFactors.card+7 ≤ m := by exact_mod_cast h6
    exact_mod_cast (show Q.primeFactors.card+6 ≥ m by omega)
  have ln := @line Q 10 1419 172 hq (by decide +kernel)
  have hg : (4:ℝ) ≤ m-1-Q.primeFactors.card := by linarith
  by_cases h195 : (m:ℝ) ≤ 195
  · have hs : log (2*H:ℝ) ≤ 10.55 := by
      have hh := log_le_log (by linarith : 0 < (m:ℝ)) h195
      have hx' : log 195 ≤ 5.274 := log_cap (n:=195) (a:=175) (b:=23)
        (by decide) (by decide) (by decide +kernel) (by norm_num)
      linarith
    have hc := ln (y:=5.5*Q.primeFactors.card) (by positivity) (by norm_num; linarith)
    exact tradeoff (by linarith : (147:ℝ) ≤ Q.primeFactors.card) hg hc hs hp hr (by norm_num)
  have hc := ln (y:=5.82*Q.primeFactors.card) (by positivity) (by norm_num; linarith)
  exact tradeoff (by linarith : (189:ℝ) ≤ Q.primeFactors.card) hg hc hx hp hr (by norm_num)

end Rudin.SignData
