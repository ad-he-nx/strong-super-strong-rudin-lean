module

public import Pivot.OddMiddleChoice

@[expose] public section

/-! PT6's centered cofactor energy estimate. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinShort RudinWindow Real
open RudinDet (energy mass pairs slot_energy)

variable {K R a : ℕ}

def residual (r : Marks K R a) (i j : Fin K) :=
  r.chart.gram i j+r.shift-(if i=j then r.chart.total+r.shift else 0)

theorem residual_energy (r : Marks K R a) :
    energy (residual r) ≤ (K:ℝ)^2*(log (2*Y K))^2 := by
  have h (i j : Fin K) : (residual r i j)^2 ≤ (log (2*Y K))^2 := by
    unfold residual
    by_cases e : i=j
    · subst j
      rw [ite_eq_left rfl,r.chart.diagonal,sub_self]
      simpa using sq_nonneg (log (2*Y K))
    rw [ite_eq_right e,sub_zero]
    exact sq_le_sq' (r.off i j e).1 (r.off i j e).2
  unfold energy mass
  calc
    _ ≤ ∑ _i : Fin K, ∑ _j : Fin K, (log (2*Y K))^2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
      ring

theorem five_gap (r : Marks K R a)
    (m5 : 0.96*(K:ℝ)*log K < log R) :
    (K:ℝ)^2*(log (2*Y K))^2 < 5*(r.chart.total+r.shift)^2 := by
  have big : 1 < (K:ℝ) := by
    exact_mod_cast (show 1 < K by have := r.many; omega)
  have large : 22 ≤ (K:ℝ) := by exact_mod_cast r.many
  have kp : 0 < (K:ℝ) := by linarith
  have lp := log_pos big
  have a : 0 ≤ log (2*Y K) := by
    apply Real.log_nonneg
    unfold Y
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 22) large]
  have b : log (2*Y K) ≤ 2 * log K := by
    have h : log (2*Y K) ≤ log ((K:ℝ)^2) := by
      apply Real.log_le_log (by unfold Y; positivity)
      unfold Y
      linarith only [sq_nonneg (K:ℝ)]
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b 2) (sq_nonneg (K:ℝ))
  have h2 : 0.96*(K:ℝ)*log K < r.chart.total+r.shift := by
    rw [r.total]
    exact lt_add_of_lt_of_nonneg m5 r.shift_nonneg
  have h3 := pow_le_pow_left₀ (by positivity) h2.le 2
  have h4 : 0 < (K:ℝ)^2*(log K)^2 := by positivity
  linarith only [h1,h3,h4]

namespace Pack
variable {r : Marks K R a} (s : Pack r)

theorem gram_zero {k : Fin K} (h : k ∈ s.slots 0) (i : Fin K) :
    pairs (r.chart.gram i) (s.vec k) = 0 := by
  unfold pairs Chart.gram
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s.vec_prime h hp]
  ring

theorem eig {k : Fin K} (h : k ∈ s.slots 0) (i : Fin K) :
    pairs (residual r i) (s.vec k) = -(r.chart.total+r.shift)*s.vec k i := by
  have hz := s.gram_zero h i
  unfold pairs at hz
  unfold pairs residual
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ite_mul,zero_mul]
  rw [hz,← Finset.mul_sum,s.vec_zero h,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ i)]
  ring

theorem few (m5 : 0.96*(K:ℝ)*log K < log R) : (s.slots 0).card ≤ 4 := by
  have nd : (s.A.det:ℝ) ≠ 0 := by exact_mod_cast s.nz
  have h := slot_energy (s.slots 0) s.addr nd (residual r) s.vec
    (fun i _ j hj => s.addr_spec i j hj) (fun _ hi => s.eig hi)
  by_contra bad
  have ge : (5:ℝ) ≤ (s.slots 0).card :=
    by exact_mod_cast (show 5 ≤ (s.slots 0).card by omega)
  exact (five_gap r m5).not_ge
    (((mul_le_mul_of_nonneg_right ge (sq_nonneg _)).trans h).trans (residual_energy r))

end Pack

end RudinOddMiddle
