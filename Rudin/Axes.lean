/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Slopes
public import Rudin.BalanceObstruction

@[expose] public section


namespace Rudin.Distances.Slopes
open Complex
variable {s : Shape} {i : Fin 3} {q A : ℕ} {z : Fin 4 → ℂ}

theorem signs (h : Slopes s i q A z) (j : Fin 4) :
    z j = axisRoots s i q A j ∨ z j = -axisRoots s i q A j := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have hh : s.delta i j ≠ 0 := by
    intro he
    have := s.dist_pos i j
    simp [Shape.dist,he] at this
  apply mul_right_cancel₀ (by exact_mod_cast hh : (s.delta i j:ℂ) ≠ 0)
  rw [h j,axis_slopes s i q A j]

theorem imag (h : Slopes s i q A z) (j : Fin 4) (hj : j.val ≤ i.val) : (z j).re = 0 := by
  rcases h.signs j with he|he <;> simp [he,axisRoots,hj]

theorem real (h : Slopes s i q A z) (j : Fin 4) (hj : i.val < j.val) : (z j).im = 0 := by
  rcases h.signs j with he|he <;> simp [he,axisRoots,not_le.mpr hj]

theorem imag_ne (h : Slopes s i q A z) (ha : 0 < A) {j k : Fin 4}
    (hj : j.val ≤ i.val) (hk : k.val ≤ i.val) (hne : j ≠ k) : (z j).im ≠ (z k).im :=
  fun he => hne (h.injective ha (Complex.ext ((h.imag j hj).trans (h.imag k hk).symm) he))

theorem real_ne (h : Slopes s i q A z) (ha : 0 < A) {j k : Fin 4}
    (hj : i.val < j.val) (hk : i.val < k.val) (hne : j ≠ k) : (z j).re ≠ (z k).re :=
  fun he => hne (h.injective ha (Complex.ext he ((h.real j hj).trans (h.real k hk).symm)))

theorem products (h : Slopes s 1 q A z) (hv : Valid s q A) (hq : s.span^2 < q) :
    (z 0).im*(z 1).im ≠ (z 2).re*(z 3).re := by
  intro he
  have h₀ := h.size 0
  have h₁ := h.size 1
  have h₂ := h.size 2
  have h₃ := h.size 3
  simp only [normSq_apply,h.imag 0 (by decide),h.imag 1 (by decide),h.real 2 (by decide),
    h.real 3 (by decide),zero_mul,zero_add,add_zero] at h₀ h₁ h₂ h₃
  apply obstruction hv hq
  apply Nat.cast_injective (R:=ℝ)
  push_cast
  rw [←h₀,←h₁,←h₂,←h₃]
  linear_combination (s.dist 1 0:ℝ)*s.dist 1 1*s.dist 1 2*s.dist 1 3*
    (congrArg (fun x : ℝ => x^2) he)

end Rudin.Distances.Slopes
