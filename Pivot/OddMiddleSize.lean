module

public import Pivot.DetSize
public import Pivot.OddMiddleCount

@[expose] public section

/-! Apply the PT6 Hadamard inequality with doubled roots. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinWindow Real
open RudinDet (mass mass_nonneg signZ hadamard)

variable {K R a : ℕ}

def charge (r : Marks K R a) (t : RudinDet.Tag K R) :=
  if t.priority = 2 then (r.right * (Y K) ^ t.expNum.val)^2 else (1:ℝ)

theorem charge_pos (r : Marks K R a) (t : RudinDet.Tag K R) : 0 < charge r t := by
  have hx := r.right_pos
  have hy := r.L_pos.trans_le r.L_le
  unfold charge
  split <;> positivity

theorem charge_log (r : Marks K R a) (t : RudinDet.Tag K R) :
    log (charge r t) =
    if t.priority = 2 then 2*log r.right+2*(t.expNum.val:ℝ)*log (Y K) else 0 := by
  have hx := r.right_pos
  have hy := r.L_pos.trans_le r.L_le
  unfold charge
  split
  · rw [log_pow,log_mul hx.ne' (by positivity),log_pow,Nat.cast_ofNat]
    ring
  · exact log_one

theorem entry_sq (r : Marks K R a) (t : RudinDet.Tag K R) (i : Fin K) :
    (row r t i:ℝ)^2 ≤ charge r t := by
  cases t with
  | constant => norm_num [row,charge,RudinDet.Tag.priority]
  | prime p =>
    cases e : r.chart.bit p.val i <;> norm_num [row,e,charge,RudinDet.Tag.priority,signZ]
  | unit j =>
    by_cases e : j=i <;> norm_num [row,charge,RudinDet.Tag.priority,e]
  | root j =>
    have e : 8*(r.n i:ℝ) < 3*(K:ℝ)^2 := by exact_mod_cast r.thin i
    have en : (r.n i:ℝ) ≤ Y K := by unfold Y; linarith only [e]
    simp only [row,charge,RudinDet.Tag.priority,RudinDet.Tag.expNum,ite_true,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (r.wide i).2 (pow_le_pow_left₀ (by positivity) en _) (by positivity) r.right_pos.le) _

namespace Pack
variable {r : Marks K R a} (s : Pack r)

theorem det_sq : (s.A.det:ℝ)^2 ≤ ∏ i, ((K:ℝ)*charge r (s.f i)) := by
  rw [Int.cast_det]
  refine (hadamard _).trans (Finset.prod_le_prod₀ (fun _ _ => mass_nonneg _) ?_)
  intro i _
  unfold mass
  calc
    _ ≤ ∑ _j : Fin K, charge r (s.f i) :=
      Finset.sum_le_sum (fun j _ => entry_sq r (s.f i) j)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

theorem charge_upper :
    (∑ i, log (charge r (s.f i))) ≤ 18*log r.right + 72*log (Y K) := by
  have hx : 0 ≤ log r.right := by
    apply log_nonneg
    unfold Marks.right
    exact_mod_cast (show 1 ≤ r.x r.hi from r.positive _)
  have hy : 0 ≤ log (Y K) := by
    apply log_nonneg
    have h : (22:ℝ) ≤ K := by exact_mod_cast r.many
    unfold Y
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 22) h]
  have hn : ((s.slots 2).card:ℝ) ≤ 9 := by exact_mod_cast s.roots_le
  have he : (∑ i ∈ s.slots 2, ((s.f i).expNum.val:ℝ)) ≤ 36 := by
    exact_mod_cast s.powers_le
  simp_rw [charge_log]
  rw [← Finset.sum_filter]
  change (∑ i ∈ s.slots 2, (2*log r.right+2*((s.f i).expNum.val:ℝ)*log (Y K))) ≤ _
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_right hn hx,mul_le_mul_of_nonneg_right he hy]

theorem det_upper :
    2*log (s.A.det:ℝ) ≤ (K:ℝ)*log K+18*log r.right+72*log (Y K) := by
  have kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by have := r.many; omega)
  have nd : (s.A.det:ℝ) ≠ 0 := by exact_mod_cast s.nz
  have h := log_le_log (sq_pos_of_ne_zero nd) s.det_sq
  rw [log_pow,Nat.cast_ofNat,log_prod (fun i _ => (mul_pos kp (charge_pos r (s.f i))).ne')] at h
  simp_rw [log_mul kp.ne' (charge_pos r _).ne'] at h
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at h
  linarith only [h,s.charge_upper]

end Pack

end RudinOddMiddle
