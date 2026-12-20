/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Prices

@[expose] public section


/-! All three products satisfy a single bound depending on the value
of the central square, valid even when it is below q times the span. -/
namespace Rudin.Distances.Arch
open Complex
noncomputable section

private theorem numeric {x y c w l r t : ℝ} (hc : 0 < c) (hw : c ≤ w)
    (hl : 0 < l) (hr : 0 < r) (ht : l+r=t) (hy : 0 ≤ y)
    (hx : x ≤ 4*c*l ∨ x ≤ c*t) (hy' : y ≤ 4*w*r ∨ y ≤ c*t) :
    x*y ≤ 4*c*w*t^2 := by
  subst t
  have hw' := hc.trans_le hw
  have ht := add_pos hl hr
  rcases hx with hx|hx <;> rcases hy' with hy'|hy'
  · refine (mul_le_mul hx hy' hy (by positivity)).trans ?_
    have hh : 4*l*r ≤ (l+r)^2 := by nlinarith [sq_nonneg (l-r)]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_pos hc hw').le]
  · have hh := hy'.trans (mul_le_mul_of_nonneg_right hw ht.le)
    refine (mul_le_mul hx hh hy (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr.le : l ≤ l+r)
      (by positivity : 0 ≤ c*w*(l+r))]
  · refine (mul_le_mul hx hy' hy (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hl.le : r ≤ l+r)
      (by positivity : 0 ≤ c*w*(l+r))]
  · have hh := hy'.trans (mul_le_mul_of_nonneg_right hw ht.le)
    refine (mul_le_mul hx hh hy (by positivity)).trans ?_
    linarith only [show 0 ≤ c*w*(l+r)^2 by positivity]

variable {s : Shape} {q A : ℕ} {z : Fin 4 → ℂ} {i : Fin 3}

theorem cost_zero (s : Shape) (i : Fin 3) (z : Fin 4 → ℂ) :
    cost s i z 0 = pair s i z 0 2 * pair s i z 1 3 := by
  simp [cost,pair,term,←s.dist_product i,d]
  ring

theorem cost_one (s : Shape) (i : Fin 3) (z : Fin 4 → ℂ) :
    cost s i z 1 = pair s i z 0 1 * pair s i z 2 3 := by
  simp [cost,pair,term,←s.dist_product i,d]
  ring

theorem cost_two (s : Shape) (i : Fin 3) (z : Fin 4 → ℂ) :
    cost s i z 2 = pair s i z 0 3 * pair s i z 1 2 := by
  simp [cost,pair,term,←s.dist_product i,d]
  ring

theorem cost_pos (h : Slopes s i q A z) (ha : 0 < A) (t : Fin 3) :
    0 < cost s i z t :=
  mul_pos (normSq_pos.mpr (h.term_ne ha t)) (by exact_mod_cast (s.pos_UV i).1)

theorem envelope (hv : Valid s q A) (h : Slopes s i q A z) (t : Fin 3) :
    cost s i z t ≤ 4*C s i q A * wide s i q A * D s ^ 2 := by
  have bound {x y : ℝ} (h₀ : 0 ≤ y) (hx : x ≤ 4*C s i q A * L s i ∨ x ≤ C s i q A * D s)
      (hy : y ≤ 4*wide s i q A * R s i ∨ y ≤ C s i q A * D s) :=
    numeric (cpos hv i) (widen _ _ _ _) (left_pos _ _) (right_pos _ _) (decomp _ _) h₀ hx hy
  have lower (j k : Fin 4) (hj : j.val ≤ i.val) :
      pair s i z j k ≤ 4*C s i q A * L s i ∨ pair s i z j k ≤ C s i q A * D s := by
    rcases le_or_gt k.val i.val with hk|hk
    · exact Or.inl (imag_pair hv h hj hk)
    · exact Or.inr (opposite hv h hj hk)
  have upper (j k : Fin 4) (hk : i.val < k.val) :
      pair s i z j k ≤ 4*wide s i q A * R s i ∨ pair s i z j k ≤ C s i q A * D s := by
    rcases le_or_gt j.val i.val with hj|hj
    · exact Or.inr (opposite hv h hj hk)
    · exact Or.inl (real_pair hv h hj hk)
  have h₀ : (0:Fin 4).val ≤ i.val := Nat.zero_le _
  have h₃ : i.val < (3:Fin 4).val := i.isLt
  have hp (j k : Fin 4) (hne : j ≠ k) := (pair_pos h hv.positive hne).le
  fin_cases t
  · change cost s i z 0 ≤ _
    rw [cost_zero]
    exact bound (hp 1 3 (by decide)) (lower 0 2 h₀) (upper 1 3 h₃)
  · change cost s i z 1 ≤ _
    rw [cost_one]
    exact bound (hp 2 3 (by decide)) (lower 0 1 h₀) (upper 2 3 h₃)
  · change cost s i z 2 ≤ _
    rw [cost_two]
    by_cases hi : i.val < (2:Fin 4).val
    · exact bound (hp 1 2 (by decide)) (lower 0 3 h₀) (upper 1 2 hi)
    · rw [mul_comm]
      exact bound (hp 0 3 (by decide)) (lower 1 2 (by omega)) (upper 0 3 h₃)

end
end Rudin.Distances.Arch
