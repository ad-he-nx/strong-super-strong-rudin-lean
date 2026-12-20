module

public import Pivot.MiddleBudget

@[expose] public section

/-! Use the first moment to bound the largest root in the same window. -/
set_option autoImplicit false
noncomputable section
namespace RudinDet
open RudinMiddle RudinShort RudinWindow Real
variable {K R a : ℕ}

theorem shift_upper (r : Marks K R a) :
    ((K:ℝ)-1)*(r.shift-log (2*Y K)) ≤ log R := by
  let B := log (2*Y K)-r.shift
  have row (i : Fin K) :
      (∑ j : Fin K, r.chart.gram i j) ≤ r.chart.total+((K:ℝ)-1)*B := by
    calc
      _ ≤ ∑ j : Fin K, ((if i=j then r.chart.total-B else 0)+B) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i=j
        · subst j
          rw [ite_eq_left rfl,r.chart.diagonal,sub_add_cancel]
        · rw [ite_eq_right h,zero_add]
          exact le_sub_iff_add_le.mpr (r.off i j h).2
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ i),
          Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
        ring
  have h := (r.chart.first_nonneg Finset.univ).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,r.total] at h
  have pos : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by have := r.many; omega)
  have h1 := nonneg_of_mul_nonneg_right h pos
  unfold B at h1
  linarith only [h1]

theorem endpoint (r : Marks K R a) :
    ((K:ℝ)-1)*(2*log r.right-2*log (Y K)) ≤ (K:ℝ)*log (4*(R:ℝ)) := by
  have h := r.log_H
  have u := shift_upper r
  have hr := r.pos
  have hx := r.right_pos
  have hy := r.L_pos.trans_le r.L_le
  unfold Marks.H Marks.spread at h
  rw [log_div (by positivity) (by positivity),log_pow,Nat.cast_ofNat,
    log_mul (by norm_num) hx.ne',log_mul (by norm_num) hy.ne'] at h
  rw [log_mul (by norm_num) hy.ne'] at u
  have ge : (0:ℝ) ≤ K-1 := by
    have : (22:ℝ) ≤ K := by exact_mod_cast r.many
    linarith
  have c : log R ≤ log (4*(R:ℝ)) :=
    log_le_log (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) R])
  linarith only [u,c,mul_le_mul_of_nonneg_left h ge]

end RudinDet
