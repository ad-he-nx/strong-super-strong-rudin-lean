/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Curve
public import Mathlib.Tactic.LinearCombination

@[expose] public section


namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {x y z w : ℚ}

def T (x z : ℚ) := (x+z)*(x*z+(E.B:ℚ)*E.C)-2*(E.B+(E.C:ℚ))*x*z
def chord (x y z w : ℚ) := (E.T x z-2*y*w)/(x-z)^2

theorem chord_add (hx : E.curve.Nonsingular x y) (hz : E.curve.Nonsingular z w)
    (hne : x ≠ z) :
    (some x y hx + some z w hz).xRep = ![E.chord x y z w,1] := by
  rw [xRep_add_of_X_ne hx hz hne]
  congr 1
  unfold chord T
  simp only [curve,zero_mul,add_zero]
  congr 1
  linear_combination E.equation.mp hx.1 + E.equation.mp hz.1

theorem chord_sub (hx : E.curve.Nonsingular x y) (hz : E.curve.Nonsingular z w)
    (hne : x ≠ z) :
    (some x y hx - some z w hz).xRep = ![E.chord x y z (-w),1] := by
  rw [xRep_sub_of_X_ne hx hz hne]
  congr 1
  unfold chord T
  simp only [curve,zero_mul,add_zero]
  congr 1
  linear_combination E.equation.mp hx.1 + E.equation.mp hz.1

theorem chord_prod (hx : E.curve.Nonsingular x y) (hz : E.curve.Nonsingular z w)
    (hne : x ≠ z) :
    E.chord x y z w * E.chord x y z (-w) * (x-z)^2 = (x*z-E.B*E.C)^2 := by
  have hh : y^2*w^2 = (x*(x-E.B)*(x-E.C))*(z*(z-E.B)*(z-E.C)) := by
    rw [E.equation.mp hx.1,E.equation.mp hz.1]
  have hp := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  unfold chord T
  rw [mul_assoc,div_mul_cancel₀ _ hp,div_mul_eq_mul_div,div_eq_iff hp]
  linear_combination -4 * hh

theorem chord_sum (x y z w : ℚ) (hne : x ≠ z) :
    (E.chord x y z w + E.chord x y z (-w)) * (x-z)^2 = 2*E.T x z := by
  unfold chord
  rw [←add_div,div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
  ring

theorem chord_outer (hx : E.curve.Nonsingular x y) (hz : E.curve.Nonsingular z w)
    (hne : x ≠ z) (h₁ : E.B ≤ x) (h₂ : E.B ≤ z) :
    (E.B:ℚ) ≤ E.chord x y z w := by
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have he := E.chord_prod hx hz hne
  have hs := E.chord_sum x y z w hne
  have hb : (0:ℚ) < E.B := by exact_mod_cast E.pos
  have hc : (E.C:ℚ) < E.B := by exact_mod_cast E.large
  have hu : (E.B:ℚ)*(x-z)^2 ≤ E.T x z := by
    have hu : 0 ≤ (x-E.B+(z-E.B))*((x-E.B)*(z-E.B)+E.B*(E.B-E.C:ℚ))+
        (2*(E.B:ℚ)+2*(E.B-E.C:ℚ))*(x-E.B)*(z-E.B) := by
      have := sub_nonneg.mpr h₁
      have := sub_nonneg.mpr h₂
      have := sub_pos.mpr hc
      positivity
    unfold T
    linarith only [hu]
  have hadd : 2*E.B ≤ E.chord x y z w + E.chord x y z (-w) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu,hs]
  have hdiff : 0 ≤ (E.chord x y z w - E.B)*(E.chord x y z (-w)-E.B) := by
    apply le_of_mul_le_mul_right _ hp
    have ht := congrArg (fun t : ℚ => E.B*t) hs
    unfold T at ht
    linarith only [ht,he,sq_nonneg ((E.B:ℚ)*E.C-E.B*x-E.B*z+x*z)]
  by_contra! h
  exact hdiff.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by linarith))

end Rudin.Elliptic.Split
