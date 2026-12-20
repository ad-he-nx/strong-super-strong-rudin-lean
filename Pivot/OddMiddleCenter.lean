module

public import Pivot.MiddleCenter
public import Pivot.OddMiddleBudget

@[expose] public section

/-! The PT5 full centered estimate. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinShort RudinWindow
open RudinMiddle (centered_scalar cauchy)

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

theorem center_upper :
    (∑ i : Fin K, ∑ j : Fin K, (r.chart.gram i j + r.shift)^2) ≤
      (K:ℝ)*(r.chart.total+r.shift)^2+(K:ℝ)*((K:ℝ)-1)*(Real.log (2*Y K))^2 := by
  let z := (r.chart.total+r.shift)^2
  let B := (Real.log (2*Y K))^2
  have row (i : Fin K) : (∑ j : Fin K, (r.chart.gram i j+r.shift)^2) ≤ z+((K:ℝ)-1)*B := by
    calc
      _ ≤ ∑ j : Fin K, ((if i=j then z-B else 0)+B) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i=j
        · subst j
          rw [ite_eq_left rfl,r.chart.diagonal,sub_add_cancel]
        · rw [ite_eq_right h,zero_add]
          exact sq_le_sq' (r.off i j h).1 (r.off i j h).2
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ i),
          Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
        ring
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at h
  unfold z B at h
  linarith only [h]

theorem centered :
    (K:ℝ)*(((K:ℝ)-1)*r.chart.squares-r.chart.total^2) ≤
      ((K:ℝ)-1)^2*(Real.log (2*Y K))^2 := by
  have h : 1 < K := by have := r.many; omega
  exact centered_scalar (by exact_mod_cast h) ((r.chart.center_lower r.shift_nonneg).trans r.center_upper)

include r
theorem full_bound :
    (K:ℝ)*((K:ℝ)-1-R.primeFactors.card)*(Real.log (R:ℝ))^2 ≤
      (R.primeFactors.card:ℝ)*((K:ℝ)-1)^2*(Real.log (2*Y K))^2 := by
  have h : 1 < (K:ℝ) := by exact_mod_cast (show 1<K by have := r.many; omega)
  have f : r.chart.total^2 ≤ (R.primeFactors.card:ℝ)*r.chart.squares :=
    cauchy (weight R) R.primeFactors
  rw [←r.total]
  linarith only [mul_le_mul_of_nonneg_left r.centered (Nat.cast_nonneg (α:=ℝ) R.primeFactors.card),
    mul_le_mul_of_nonneg_left f (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (sub_nonneg.mpr h.le))]

end Marks

end RudinOddMiddle
