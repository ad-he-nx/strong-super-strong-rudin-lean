/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MidProduct
public import Rudin.Unrestricted

@[expose] public section


/-! A long run first forces two moderately wide blocks. Each later
four-gap block is then far enough from the origin to use the stronger
height estimate. This improves the cutoff without a new search. -/
namespace Rudin
open Real Signs Distances

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 32000 in
theorem Rival.high_floor (r : Rival n q a v) (hn : 300 ≤ n) (hu : n < 313) :
    1893 + 7*((n:ℝ)-300) ≤ log (q.natAbs:ℝ) := by
  obtain ⟨Q,hQ,d⟩ := r.signData (by omega)
  have hc := d.mid_rank (by omega) (by omega)
  have ht : (n:ℝ)+1 ≤ Q.primeFactors.card+4 := by exact_mod_cast hc
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hq := d.positive.trans d.large
  have hl := lower_total (by decide : 0 < 1952) hq
  rw [show (tbl 1952).1 = 297 by decide +kernel] at hl
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^2732)
    (by exact_mod_cast (show 2^2732 ≤ (tbl 1952).2 by decide +kernel) :
      (2:ℝ)^2732 ≤ (tbl 1952).2)
  rw [log_pow] at hh
  have h₀ : 7 ≤ log 1952 := by
    have := log_le_log (by positivity : (0:ℝ) < 2^21) (by norm_num : (2:ℝ)^21 ≤ 1952^2)
    rw [log_pow,log_pow] at this
    norm_num only [Nat.cast_ofNat] at this
    linarith [log_two_gt_d9]
  have h₁ := log_le_log (by exact_mod_cast hq : 0 < (Q:ℝ)) (by exact_mod_cast hQ : (Q:ℝ) ≤ q.natAbs)
  norm_num only [Nat.cast_ofNat] at hh hl
  linarith only [log_two_gt_d9,hh,hl,h₁,ht,
    mul_le_mul_of_nonneg_left h₀ (by linarith : (0:ℝ) ≤ Q.primeFactors.card-297)]

theorem Rival.high_spacing (r : Rival n q a v) (h : HeightInput)
    (hn : 300 ≤ n) (hu : n < 313) (i : ℕ) (hi : i+4 ≤ n) :
    v i + 341 ≤ v (i+4) ∧ (682 ≤ v i → v i + (455+5*(n-300)) ≤ v (i+4)) := by
  obtain ⟨s,A,hv,hs,hA⟩ := window r.toChain (by have := r.step; omega) r.positive r.primitive hi
  have hp := s.pos
  have hl := r.high_floor hn hu
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · by_contra! hbad
    have hx := Signs.log_cap (n:=340) (a:=59) (b:=7) (x:=5.846)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    have ht := log_le_log (by positivity : 0 < (s.span:ℝ))
      (by exact_mod_cast (show s.span ≤ 340 by omega) : (s.span:ℝ) ≤ 340)
    norm_num only [Nat.cast_ofNat] at hx
    linarith only [hl,h.general hv,ht,hx,hn']
  · intro hm
    by_contra! hbad
    have hs' : s.span ≤ 454+5*(n-300) := by omega
    have hq : s.span^2 < q.natAbs := (Nat.pow_le_pow_left (by omega : s.span ≤ 3*(n+1)) 2).trans_lt
      (r.big_step (by omega))
    have ht := h.close hv hq ((Nat.mul_le_mul_left _ (by omega : s.span ≤ v i)).trans_lt hA)
    have hx := Signs.log_cap (n:=454) (a:=256) (b:=29) (x:=6.12)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    have hw := log_le_sub_one_of_pos (by positivity : 0 < (s.span:ℝ)/454)
    rw [log_div (by positivity) (by norm_num)] at hw
    have hsp : (s.span:ℝ) ≤ 454+5*((↑(n-300:ℕ)):ℝ) := by exact_mod_cast hs'
    rw [Nat.cast_sub hn] at hsp
    norm_num only [Nat.cast_ofNat] at hx hsp
    linarith only [hl,ht,hx,hw,hsp,hn']

end Rudin
