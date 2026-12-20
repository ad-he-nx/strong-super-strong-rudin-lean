/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MomentCost

@[expose] public section


namespace Rudin.Signs
open Finset Real

private theorem up_table {k a : ℕ} (h : (tbl k).2 ≤ 2^a) :
    log ((tbl k).2:ℝ) ≤ a*log 2 := by
  have hp : 0 < (tbl k).2 := by
    rw [←(sieve_eval k).2]
    exact prod_pos fun _ hx => sieve_pos hx
  have hl := log_le_log (by positivity : 0 < ((tbl k).2:ℝ))
    (by exact_mod_cast h : ((tbl k).2:ℝ) ≤ 2^a)
  rwa [log_pow] at hl

private theorem down_table {k a : ℕ} (h : 2^a ≤ (tbl k).2) :
    (a:ℝ)*log 2 ≤ log ((tbl k).2:ℝ) := by
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^a)
    (by exact_mod_cast h : (2:ℝ)^a ≤ (tbl k).2)
  rwa [log_pow] at hl

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem cost_bound (Q : ℕ) : cost Q 1904 ≤ 1835 := by
  have c₀ : cost Q 0 = 0 := by simp [cost,sieve]
  have t1 : (tbl 61).1 = 17 ∧ (tbl 61).2 ≤ 2^71 := by decide +kernel
  have p1 := up_table t1.2
  have c1 := cost_step Q (by decide : 0 ≤ 61) (by decide) 3.775 (by norm_num) (by norm_num)
  rw [show (tbl 0).1 = 0 by rfl,t1.1] at c1
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at p1 c1
  have t2 : (tbl 122).1 = 30 ∧ (tbl 122).2 ≤ 2^155 := by decide +kernel
  have p2 := up_table t2.2
  have c2 := cost_step Q (by decide : 61 ≤ 122) (by decide) 4.45 (by norm_num) (by norm_num)
  rw [t1.1,t2.1] at c2
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at p2 c2
  have t3 : (tbl 245).1 = 53 ∧ (tbl 245).2 ≤ 2^327 := by decide +kernel
  have p3 := up_table t3.2
  have c3 := cost_step Q (by decide : 122 ≤ 245) (by decide) 5.15 (by norm_num) (by norm_num)
  rw [t2.1,t3.1] at c3
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at p3 c3
  have t4 : (tbl 490).1 = 93 ∧ (tbl 490).2 ≤ 2^667 := by decide +kernel
  have p4 := up_table t4.2
  have c4 := cost_step Q (by decide : 245 ≤ 490) (by decide) 5.85 (by norm_num) (by norm_num)
  rw [t3.1,t4.1] at c4
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at p4 c4
  have t5 : (tbl 973).1 = 164 ∧ (tbl 973).2 ≤ 2^1340 := by decide +kernel
  have p5 := up_table t5.2
  have c5 := cost_step Q (by decide : 490 ≤ 973) (by decide) 6.54 (by norm_num) (by norm_num)
  rw [t4.1,t5.1] at c5
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at p5 c5
  have t6 : (tbl 1904).1 = 291 ∧ 2^2667 ≤ (tbl 1904).2 := by decide +kernel
  have p6 := down_table t6.2
  have c6 := cost_step Q (by decide : 973 ≤ 1904) (by decide) 7.22 (by norm_num) (by norm_num)
  rw [t5.1,t6.1] at c6
  norm_num only [Nat.cast_zero,Nat.cast_ofNat] at p6 c6
  linarith only [c₀,log_two_gt_d9,log_two_lt_d9,c1,p1,c2,p2,c3,p3,c4,p4,c5,p5,c6,p6]

theorem prime_moment {Q : ℕ} (hq : 0 < Q) :
    7.55 * log (Q:ℝ) - 1835 ≤ ∑ p ∈ Q.primeFactors, wt Q p^2 := by
  linarith only [moment_cost hq,cost_bound Q]

end Rudin.Signs
