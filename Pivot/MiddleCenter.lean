module

public import Pivot.MiddleBudget

@[expose] public section

/-! Exact centered estimate M2 with separate diagonal accounting.
The tail completion below is specialized to four omitted weights. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort RudinWindow

theorem cauchy (f : ℕ → ℝ) (I : Finset ℕ) :
    (∑ p ∈ I, f p)^2 ≤ (I.card:ℝ)*∑ p ∈ I, (f p)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) f

theorem centered_scalar {k S W B z : ℝ} (hk : 1 < k)
    (raw : k^2 * (S+z^2) ≤ k*(W+z)^2+k*(k-1)*B^2) :
    k*((k-1)*S-W^2) ≤ (k-1)^2 * B^2 := by
  have h : k*(S+z^2) ≤ (W+z)^2+(k-1)*B^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < k by linarith only [hk])
    linarith only [raw]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hk.le),
    sq_nonneg ((k-1)*z-W)]

theorem tail_scalar {k s S W V B C : ℝ} (hk : 5 < k) (hs : 4 ≤ s)
    (cen : k*((k-1)*S-W^2) ≤ (k-1)^2*B^2)
    (left : (W-V)^2 ≤ 4*(S-C)) (right : V^2 ≤ (s-4)*C) :
    k*(k-1-s)*V^2 ≤ (k-1)*(s-4)*(k-5)*B^2 := by
  have pk : 0 < k := by linarith only [hk]
  have one : 0 < k-1 := by linarith only [hk]
  have five := sub_pos.mpr hk
  have four := sub_nonneg.mpr hs
  have comp : (k-5)*W^2 ≤ (k-1)*(k-5)*(S-C)+(k-1)*V^2 := by
    linarith only [mul_le_mul_of_nonneg_left left (mul_nonneg one.le five.le),
      sq_nonneg ((k-5)*W-(k-1)*V)]
  have raw : (k-1)*(k-1-s)*V^2 ≤ (s-4)*(k-5)*((k-1)*S-W^2) := by
    linarith only [mul_le_mul_of_nonneg_left comp four,
      mul_le_mul_of_nonneg_left right (mul_nonneg one.le five.le)]
  apply le_of_mul_le_mul_left _ one
  linarith only [mul_le_mul_of_nonneg_left raw pk.le,
    mul_le_mul_of_nonneg_left cen (mul_nonneg four five.le)]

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

theorem tail_bound {U : Finset ℕ} (sub : U ⊆ R.primeFactors)
    (size : U.card + 4 = R.primeFactors.card) :
    (K:ℝ)*((K:ℝ)-1-R.primeFactors.card)*(∑ p ∈ U, weight R p)^2 ≤
      ((K:ℝ)-1)*((R.primeFactors.card:ℝ)-4)*((K:ℝ)-5)*(Real.log (2*Y K))^2 := by
  have left := cauchy (weight R) (R.primeFactors \ U)
  rw [Finset.sum_sdiff_eq_sub sub,Finset.sum_sdiff_eq_sub sub,
    Finset.card_sdiff_of_subset sub,show R.primeFactors.card-U.card=4 by omega,Nat.cast_ofNat] at left
  have right := cauchy (weight R) U
  have sz : (U.card:ℝ)+4 = R.primeFactors.card := by exact_mod_cast size
  rw [show (U.card:ℝ)=(R.primeFactors.card:ℝ)-4 by linarith only [sz]] at right
  have hk : 5 < (K:ℝ) := by exact_mod_cast (show 5<K by have := r.many; omega)
  have hs : (4:ℝ) ≤ R.primeFactors.card := by exact_mod_cast (show 4≤R.primeFactors.card by omega)
  exact tail_scalar hk hs r.centered left right

end Marks
end RudinMiddle
