/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Adaptive

@[expose] public section


/-! A lower bound on the second moment of prime-power weights. A small
prime can fall short of the linear bound, but it can occur only once.
On each interval a tangent to the square gives an upper bound on the loss. -/
namespace Rudin.Signs
open Finset Real
noncomputable section

def charge (Q p : ℕ) : ℝ :=
  if p ∈ Q.primeFactors then max 0 (7.55 * wt Q p - wt Q p ^ 2) else 0

def cost (Q K : ℕ) := ∑ p ∈ sieve K, charge Q p

theorem price_limit : 7.55 ≤ log 1904 ∧ log 1904 ≤ 7.56 := by
  constructor
  · have hh := log_floor (n:=1904) (d:=1) (b:=700) (a:=7626) (x:=7.55)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    simpa using hh
  · simpa using log_cap (n:=1904) (a:=1090) (b:=100) (x:=7.56)
      (by decide) (by decide) (by decide +kernel) (by norm_num)

theorem charge_high {Q p : ℕ} (hp : p ∈ Q.primeFactors) (hk : 1904 ≤ p) :
    charge Q p = 0 := by
  have hh : 7.55 ≤ wt Q p :=
    price_limit.1.trans ((log_le_log (by norm_num : (0:ℝ) < 1904)
      (by exact_mod_cast hk : (1904:ℝ) ≤ p)).trans (wt_prime p hp))
  rw [charge,ite_eq_left hp,max_eq_left]
  nlinarith

theorem moment_cost {Q : ℕ} (hq : 0 < Q) :
    7.55*log (Q:ℝ) - (∑ p ∈ Q.primeFactors, wt Q p^2) ≤ cost Q 1904 := by
  have he : ∑ p ∈ Q.primeFactors, charge Q p = cost Q 1904 := by
    have hu : ∑ p ∈ Q.primeFactors ∪ sieve 1904, charge Q p =
        ∑ p ∈ Q.primeFactors, charge Q p := by
      symm
      exact sum_subset subset_union_left (fun p _ hp => by simp [charge,hp])
    rw [←hu,cost]
    symm
    apply sum_subset subset_union_right
    intro p hp hx
    have hw := (mem_union.mp hp).resolve_right hx
    exact charge_high hw (le_of_not_gt fun h => hx (sieve_mem (Nat.prime_of_mem_primeFactors hw) h))
  rw [←he,←wt_sum hq,mul_sum,←sum_sub_distrib]
  exact sum_le_sum fun p hp => by rw [charge,ite_eq_left hp];exact le_max_right _ _

theorem cost_step (Q : ℕ) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ 1904)
    (t : ℝ) (ht : 0 ≤ 2*t-7.55) (hu : (2*t-7.55)*7.56 ≤ t^2) :
    cost Q l ≤ cost Q k + ((tbl l).1-(tbl k).1 : ℝ)*t^2 -
      (2*t-7.55)*(log ((tbl l).2:ℝ) - log ((tbl k).2:ℝ)) := by
  have hs : sieve k ⊆ sieve l := filter_subset_filter _ (range_mono hk)
  let f (p : ℕ) := t^2 - (2*t-7.55)*log (p:ℝ) - charge Q p
  have hf : ∑ p ∈ sieve k, f p ≤ ∑ p ∈ sieve l, f p := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro p hp _
    have hv := (mem_range.mp (mem_filter.mp hp).1).le.trans hl
    have hw := (log_le_log (by exact_mod_cast sieve_pos hp : 0 < (p:ℝ))
      (by exact_mod_cast hv : (p:ℝ) ≤ 1904)).trans price_limit.2
    have hz := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hw ht).trans hu)
    unfold f
    apply sub_nonneg.mpr
    rw [charge]
    split
    next h =>
      apply max_le hz
      linarith only [mul_le_mul_of_nonneg_left (wt_prime _ h) ht,sq_nonneg (wt Q p-t)]
    next => exact hz
  unfold f at hf
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,
    log_sieve,(sieve_eval l).1,(sieve_eval k).1] at hf
  unfold cost
  linarith only [hf]

end
end Rudin.Signs
