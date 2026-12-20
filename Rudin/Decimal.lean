/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.RootTest
public import Rudin.Unrestricted
public import Rudin.Large

@[expose] public section


namespace Rudin.Test
open Real Distances

/-- Exclusive decimal upper bound on the step for each hit number.
These cutoffs are conditional on the three height estimates. -/
def digits (n : ℕ) := if n = 4 then 342 else if n < 12 then 498 else if n < 152 then 772 else 858

theorem log_decimal {d q : ℕ} (hq : 0 < q)
    (h : log (q:ℝ) < d*2.30258) : q < 10^d := by
  have ht : 2.30258 ≤ log 10 := by
    rw [show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_gt_d9,log_five_gt_d9]
  have hh : (q:ℝ) < 10^d := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact h.trans_le (mul_le_mul_of_nonneg_left ht (by positivity))
  exact_mod_cast hh

theorem eight_bound {a q : ℤ} {v : ℕ → ℕ} (h : HeightInput) (r : Rival 4 q a v) :
    log (q.natAbs:ℝ) < 786 := by
  obtain ⟨s,A,hs,he,_⟩ := window r.toChain (by have := r.step; omega) r.positive
    r.primitive (by decide : 0+4 ≤ 4)
  have hh := h.general hs
  have hs' : s.span ≤ 7 := by
    have hu := r.short
    rw [show pos 4 = 7 by decide] at hu
    change v 0 + s.span = v 4 at he
    omega
  have hc := Signs.log_cap (n:=7) (a:=73) (b:=26) (x:=1.9462)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  have hl := log_le_log (by exact_mod_cast s.pos : 0 < (s.span:ℝ))
    (by exact_mod_cast hs' : (s.span:ℝ) ≤ (7:ℕ))
  linarith only [hh,hl.trans hc]

theorem limit {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} (h : HeightInput) (r : Rival n q a v) :
    n < 313 ∧ q.natAbs < 10^digits n := by
  have hn : n < 313 := lt_of_not_ge fun hl => large_exclude h.five n hl r
  refine ⟨hn,log_decimal (by have := r.step; omega) ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := r.finite_heights h hn
  unfold digits
  split_ifs with he hsmall hmid <;> push_cast
  · subst n
    linarith only [eight_bound h r]
  · linarith only [h₃ hsmall]
  · linarith only [h₂ hmid]
  · linarith only [h₁]

end Rudin.Test
