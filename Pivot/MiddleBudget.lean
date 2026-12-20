module

public import Pivot.MiddleGeometry

@[expose] public section

/-! Sharp Gram inequalities in logarithms of normalized distances. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort RudinWindow

theorem odd_plus {x y : ℕ} (a : Odd x) (b : Odd y) : 2 ∣ x+y := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨u,hu⟩ := b
  omega

theorem odd_minus {x y : ℕ} (a : Odd x) (b : Odd y) : 2 ∣ x-y := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨u,hu⟩ := b
  omega

theorem halved {R z : ℕ} (S : Finset ℕ) (sub : S ⊆ R.primeFactors)
    (even : 2 ∣ z) (div : ∀ p ∈ S, 2*pp R p ∣ z) :
    2*(∏ p ∈ S, pp R p) ∣ z := by
  obtain ⟨v,rfl⟩ := even
  exact Nat.mul_dvd_mul_left _ (product_dvd S sub
    (fun p hp => (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (div p hp)))

theorem fee {R z : ℕ} {b : ℝ} (pos : 0 < R) (S : Finset ℕ) (sub : S ⊆ R.primeFactors)
    (hz : 0 < z) (even : 2 ∣ z) (div : ∀ p ∈ S, 2*pp R p ∣ z)
    (eq : Real.log (R:ℝ)+b = 2*∑ p ∈ S, weight R p) :
    Real.log (4*(R:ℝ))+b ≤ 2*Real.log (z:ℝ) := by
  obtain ⟨v,rfl⟩ := even
  have hv : 0 < v := by omega
  have bound := weight_sum_le hv S sub (fun p hp =>
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (div p hp))
  have eq4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [Real.log_mul (by norm_num) (by positivity),Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity)]
  linarith only [eq,eq4,bound]

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

theorem log_plus {i j : Fin K} (lt : i < j) :
    Real.log (4*(R:ℝ))+r.chart.gram i j ≤ 2*Real.log ((r.x j:ℝ)-r.x i) := by
  have eq := r.chart.equal_signs i j
  rw [r.total] at eq
  rw [←Nat.cast_sub (r.sorted lt).le]
  refine fee r.pos _ (Finset.filter_subset _ _) (Nat.sub_pos_of_lt (r.sorted lt))
    (odd_minus (r.odd _) (r.odd _)) ?_ eq
  intro p hp
  exact r.agree (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

theorem log_minus (i j : Fin K) :
    Real.log (4*(R:ℝ))-r.chart.gram i j ≤ 2*Real.log ((r.x j:ℝ)+r.x i) := by
  have eq := r.chart.unequal_signs i j
  rw [r.total,sub_eq_add_neg] at eq
  rw [←Nat.cast_add,sub_eq_add_neg]
  refine fee r.pos _ (Finset.filter_subset _ _)
    ((r.positive j).trans_le (Nat.le_add_right _ _))
    (odd_plus (r.odd _) (r.odd _)) ?_ eq
  intro p hp
  exact r.differ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

def shift : ℝ := (Real.log r.H - Real.log r.L)/2

theorem shift_nonneg : 0 ≤ r.shift :=
  div_nonneg (sub_nonneg.mpr (Real.log_le_log r.L_pos r.L_le_H)) (by norm_num)

theorem total_band : Real.log r.L + Real.log r.H ≤ 2*Real.log (2*Y K) := by
  have upper : r.L*r.H ≤ (2*Y K)^2 :=
    r.identity.trans (pow_le_pow_left₀ (add_nonneg (r.L_pos.le.trans r.L_le) r.L_pos.le)
      (by linarith only [r.L_le] : Y K+r.L ≤ 2*Y K) 2)
  have f := Real.log_le_log (mul_pos r.L_pos r.H_pos) upper
  rwa [Real.log_mul r.L_pos.ne' r.H_pos.ne',Real.log_pow,Nat.cast_ofNat] at f

theorem log_H : Real.log r.H ≤ Real.log (2*Y K)+r.shift := by
  unfold shift
  linarith only [r.total_band]

theorem band {i j : Fin K} (lt : i < j) :
    -Real.log r.H ≤ r.chart.gram i j ∧ r.chart.gram i j ≤ Real.log r.L := by
  have hR := r.pos
  have l := r.len_pos
  have s := r.spread_pos
  have x : (0:ℝ)<r.x i := by exact_mod_cast r.positive _
  have y : (r.x i:ℝ)<r.x j := by exact_mod_cast r.sorted lt
  have f := r.wide i
  have g := r.wide j
  have h := Real.log_le_log (sub_pos.mpr y) (show (r.x j:ℝ)-r.x i ≤ r.len by
    unfold len
    linarith only [f.1,g.2])
  have e := Real.log_le_log (add_pos (x.trans y) x)
    (show (r.x j:ℝ)+r.x i ≤ r.spread by unfold spread; linarith only [f.2,g.2])
  unfold H L
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  exact ⟨by linarith only [e,r.log_minus i j],by linarith only [h,r.log_plus lt]⟩

theorem off (i j : Fin K) (ne : i ≠ j) :
    -Real.log (2*Y K) ≤ r.chart.gram i j + r.shift ∧
    r.chart.gram i j + r.shift ≤ Real.log (2*Y K) := by
  have f : -Real.log r.H ≤ r.chart.gram i j ∧ r.chart.gram i j ≤ Real.log r.L := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact r.band lt
    · rw [r.chart.symmetric]
      exact r.band gt
  unfold shift
  exact ⟨by linarith only [f.1,r.total_band],by linarith only [f.2,r.total_band]⟩

end Marks
end RudinMiddle
