/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Integral

@[expose] public section


namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable (E : Split) {P : E.Pt} {x : ℚ}

def Twice (P : E.Pt) : Prop := ∃ R : E.Pt, E.Outer R ∧ R+R=P

theorem twice_neg (P : E.Pt) : E.Twice (-P) ↔ E.Twice P := by
  constructor
  · rintro ⟨R,hr,he⟩
    exact ⟨-R,(E.outer_neg R).mpr hr,by rw [←neg_add_rev,he,neg_neg]⟩
  · rintro ⟨R,hr,he⟩
    exact ⟨-R,(E.outer_neg R).mpr hr,by rw [←neg_add_rev,he]⟩

private theorem root {a : ℚ} (h : IsSquare a) : ∃ t : ℚ, 0 ≤ t ∧ t^2=a := by
  obtain ⟨t,ht⟩ := h
  exact ⟨|t|,abs_nonneg _,by rw [sq_abs,ht,sq]⟩

theorem halve (hp : E.Outer P) (he : P.xRep = ![x,1]) (hx : IsSquare x)
    (hb : IsSquare (x-E.B)) (hc : IsSquare (x-E.C)) : E.Twice P := by
  obtain ⟨r,hr,h₀⟩ := root hx
  obtain ⟨s,hs,h₁⟩ := root hb
  obtain ⟨t,ht,h₂⟩ := root hc
  have hB : (E.B:ℚ) = r^2-s^2 := by linarith
  have hC : (E.C:ℚ) = r^2-t^2 := by linarith
  have hu : E.B ≤ x := by simpa [Outer,he] using hp
  have hbp : (0:ℚ) < E.B := by exact_mod_cast E.pos
  have hcl : (E.C:ℚ) < E.B := by exact_mod_cast E.large
  have hr' : 0 < r := by nlinarith
  have ht' : 0 < t := by nlinarith
  let X := (r+s)*(r+t)
  let Y := (r+s)*(r+t)*(s+t)
  have hy : 0 < Y := by unfold Y; positivity
  have hu : E.curve.Nonsingular X Y := by
    apply E.smooth
    rw [hB,hC]
    unfold X Y
    ring
  let R : E.Pt := some X Y hu
  have ho : E.Outer R := by
    apply (E.outer_some hu).mpr
    rw [hB]
    unfold X
    nlinarith [mul_nonneg hr hs,mul_nonneg hr ht,mul_nonneg hs ht]
  have h₂ : (R+R).xRep = P.xRep := by
    unfold R
    rw [he,E.tangent_rep hu hy.ne',hB,hC,←h₀]
    congr 1
    rw [div_eq_iff (by positivity)]
    unfold X Y
    ring
  rcases Point.xRep_eq_xRep_iff.mp h₂ with hh|hh
  · exact ⟨R,ho,hh⟩
  · exact (E.twice_neg P).mp ⟨R,ho,hh⟩

theorem square_of_twice (he : P.xRep = ![x,1]) (h : E.Twice P) :
    IsSquare x ∧ IsSquare (x-E.B) ∧ IsSquare (x-E.C) := by
  obtain ⟨R,_,rfl⟩ := h
  have hinf : (0:E.Pt).xRep ≠ ![x,1] := by
    intro he
    have := congrFun he 1
    exact zero_ne_one this
  cases R with
  | zero =>
    change ((0:E.Pt)+0).xRep = _ at he
    rw [add_zero] at he
    exact (hinf he).elim
  | some z w hz =>
    have hw : w ≠ 0 := by
      intro hw
      have hy : w = E.curve.negY z w := by simp [negY,curve,hw]
      rw [add_self_of_Y_eq hy] at he
      exact hinf he
    rw [E.tangent_rep hz hw] at he
    have hh : (z^2-E.B*E.C)^2/(4*w^2) = x := congrFun he 0
    rw [←hh]
    refine ⟨⟨(z^2-E.B*E.C)/(2*w),?_⟩,⟨(z^2-2*E.B*z+E.B*E.C)/(2*w),?_⟩,
      ⟨(z^2-2*E.C*z+E.B*E.C)/(2*w),?_⟩⟩
    · ring
    · field_simp
      rw [E.equation.mp hz.1]
      ring
    · field_simp
      rw [E.equation.mp hz.1]
      ring

end Rudin.Elliptic.Split
