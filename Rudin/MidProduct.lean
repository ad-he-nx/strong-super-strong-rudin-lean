/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MidGap
public import Rudin.Large

@[expose] public section


/-! Products of small primes give natural, base-two and decimal bounds.
The decimal estimate uses the tangent with slope log(1000). -/
namespace Rudin
open Finset Real Signs RudinABC

variable {m Q H K n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem SignData.prime_floor (d : SignData m Q H) (hm : 153 ≤ m) (hu : m ≤ 313)
    (hk : 0 < K) (hc : (tbl K).1+4 ≤ m) :
    (tbl K).2 ≤ Q := by
  have hh := d.mid_rank hm hu
  have ha := lower_total hk (d.positive.trans d.large)
  have hc' : ((tbl K).1:ℝ) ≤ Q.primeFactors.card := by
    exact_mod_cast (show (tbl K).1 ≤ Q.primeFactors.card by omega)
  have hv := mul_nonneg (sub_nonneg.mpr hc') (log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ K))
  have hs : 0 < (tbl K).2 := by
    rw [←(sieve_eval K).2]; exact prod_pos fun _ h => sieve_pos h
  have h := (log_le_log_iff (by exact_mod_cast hs : 0 < ((tbl K).2:ℝ))
    (by exact_mod_cast d.positive.trans d.large : 0 < (Q:ℝ))).mp (by linarith)
  exact_mod_cast h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3200000 in
theorem Rival.mid_lower (r : Rival n q a v) (hn : 152 ≤ n) (hu : n < 313) :
    ∀ K : ℕ, 0 < K → (tbl K).1+3 ≤ n → (tbl K).2 ≤ q.natAbs := by
  obtain ⟨Q,hQ,d⟩ := r.signData (by omega)
  intro K hk hc
  exact (d.prime_floor (by omega) (by omega) hk (by omega)).trans hQ

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3200000 in
theorem Rival.mid_log (r : Rival n q a v) (hn : 152 ≤ n) (hu : n < 313) :
    826 < log (q.natAbs:ℝ) := by
  have h := r.mid_lower hn hu 860 (by decide)
    (by rw [show (tbl 860).1 = 149 by decide +kernel]; omega)
  have hc := (show 2^1192 ≤ (tbl 860).2 by decide +kernel).trans h
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^1192)
    (by exact_mod_cast hc : (2:ℝ)^1192 ≤ q.natAbs)
  rw [log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [log_two_gt_d9]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
theorem Rival.mid_exponential (r : Rival n q a v) (hn : 152 ≤ n) :
    10^(358+3*(n-152)) < q.natAbs := by
  by_cases hu : 313 ≤ n
  · apply lt_of_le_of_lt _ (r.exponential hu)
    apply Nat.pow_le_pow_right (by decide); omega
  obtain ⟨Q,hQ,d⟩ := r.signData (by omega)
  have ht := d.mid_rank (by omega) (by omega)
  have hl := lower_total (by decide : 0 < 1000) (d.positive.trans d.large)
  rw [show (tbl 1000).1 = 168 by decide +kernel] at hl
  have hh := log_lt_log (by positivity : (0:ℝ) < 10^415)
    (by exact_mod_cast (show 10^415 < (tbl 1000).2 by decide +kernel) :
      (10:ℝ)^415 < (tbl 1000).2)
  rw [log_pow] at hh
  have h₁ : (n:ℝ)+1 ≤ Q.primeFactors.card+4 := by exact_mod_cast ht
  have h₂ := mul_le_mul_of_nonneg_right h₁ (log_nonneg (by norm_num : (1:ℝ) ≤ 10))
  have he : log (1000:ℝ) = 3*log 10 := by
    rw [show (1000:ℝ) = 10^3 by norm_num,log_pow]; norm_num
  norm_num only [Nat.cast_ofNat] at hl hh
  rw [he] at hl
  have hq : (0:ℝ) < Q := by exact_mod_cast d.positive.trans d.large
  have hx : (10:ℝ)^(358+3*(n-152)) < Q := by
    apply (log_lt_log_iff (by positivity) hq).mp
    rw [log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn]
    push_cast
    linarith only [h₂,hh,hl]
  exact lt_of_lt_of_le (by exact_mod_cast hx) hQ

end Rudin
