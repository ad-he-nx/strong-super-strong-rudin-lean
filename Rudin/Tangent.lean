/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Chord

@[expose] public section


namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {x y : ℚ}

theorem tangent_rep (hx : E.curve.Nonsingular x y) (hy : y ≠ 0) :
    (some x y hx + some x y hx).xRep =
      ![(x^2-E.B*E.C)^2/(4*y^2),1] := by
  have hn : y ≠ E.curve.negY x y := by
    simp only [negY,curve,zero_mul,sub_zero]
    intro he
    apply hy
    linarith
  rw [Point.xRep_add_self_of_Y_ne hx hn]
  congr 1
  simp only [b₄,b₆,b₂,b₈,curve]
  rw [E.equation.mp hx.1]
  ring

theorem outer_double {P : E.Pt} (h : E.Outer P) : E.Outer (P+P) := by
  cases P with
  | zero => change E.Outer (0+0); simp
  | some x y hx =>
    by_cases hy : y = 0
    · have h' : y = E.curve.negY x y := by simp [negY,curve,hy]
      rw [add_self_of_Y_eq h']
      exact E.outer_zero
    unfold Outer
    rw [E.tangent_rep hx hy]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one]
    rw [le_div_iff₀ (by positivity),E.equation.mp hx.1]
    linarith only [sq_nonneg (x^2-2*E.B*x+E.B*E.C)]

theorem ratio_double {P : E.Pt} (h : E.Outer P) :
    E.ratio (P+P)*(1-E.B*E.C*(E.ratio P)^2)^2 =
      4*E.ratio P*(1-E.B*E.ratio P)*(1-E.C*E.ratio P) := by
  cases P with
  | zero =>
    have h₀ : (Point.zero : E.Pt) = 0 := rfl
    simp [h₀]
  | some x y hx =>
    have hb : (0:ℚ) < E.B := by exact_mod_cast E.pos
    have hc : (E.C:ℚ) < E.B := by exact_mod_cast E.large
    have hu := (E.outer_some hx).mp h
    have hp := hb.trans_le hu
    have hf : 0 < x^2-E.B*E.C := by
      nlinarith only [mul_lt_mul_of_pos_left hc hb,pow_le_pow_left₀ hb.le hu 2]
    rw [ratio_some]
    by_cases hy : y = 0
    · have h' : y = E.curve.negY x y := by simp [negY,curve,hy]
      rw [add_self_of_Y_eq h',ratio_zero]
      have he := E.equation.mp hx.1
      rw [hy] at he
      field_simp
      linarith
    unfold ratio
    rw [E.tangent_rep hx hy]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_div,inv_div]
    field_simp
    rw [E.equation.mp hx.1]

theorem outer_add {P Q : E.Pt} (hp : E.Outer P) (hq : E.Outer Q) : E.Outer (P+Q) := by
  have h₀ : (Point.zero : E.Pt) = 0 := rfl
  cases P with
  | zero => rwa [h₀,zero_add]
  | some x y hx =>
    cases Q with
    | zero => rwa [h₀,add_zero]
    | some z w hz =>
      rcases eq_or_ne x z with he|hne
      · rcases (X_eq_iff (h₁:=hx) (h₂:=hz)).mp he with he|he
        · rw [he]; exact E.outer_double hq
        · rw [he,neg_add_cancel]; exact E.outer_zero
      unfold Outer
      rw [E.chord_add hx hz hne]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one]
      exact E.chord_outer hx hz hne ((E.outer_some hx).mp hp) ((E.outer_some hz).mp hq)

theorem outer_sub {P Q : E.Pt} (hp : E.Outer P) (hq : E.Outer Q) : E.Outer (P-Q) := by
  rw [sub_eq_add_neg]
  exact E.outer_add hp ((E.outer_neg Q).mpr hq)

end Rudin.Elliptic.Split
