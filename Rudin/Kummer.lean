/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Halving

@[expose] public section


/-! Full two-descent on the outer component. The two factors z and
z-C are nonzero even at the finite point of order two. -/
namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {x y z w : ℚ} {P Q : E.Pt}

theorem third_square (h : E.curve.Nonsingular x y) (hu : E.B ≤ x)
    (hx : IsSquare x) (hc : IsSquare (x-E.C)) : IsSquare (x-E.B) := by
  have hb : (0:ℚ) < E.B := by exact_mod_cast E.pos
  have hC : (E.C:ℚ) < E.B := by exact_mod_cast E.large
  have he : x-E.B = y^2/(x*(x-E.C)) := by
    have hh := sub_pos.mpr (hC.trans_le hu)
    have := hb.trans_le hu
    rw [eq_div_iff (by positivity),E.equation.mp h.1]
    ring
  rw [he]
  exact (IsSquare.sq _).div (hx.mul hc)

theorem chord_square (hx : E.curve.Nonsingular x y) (hz : E.curve.Nonsingular z w)
    (hne : x ≠ z) (e : ℚ) (he : e*(e-E.B)*(e-E.C)=0) :
    IsSquare (((x-e)*(z-e))*(E.chord x y z (-w)-e)) := by
  refine ⟨((z-e)*y+(x-e)*w)/(x-z),?_⟩
  have hd := sub_ne_zero.mpr hne
  unfold chord T
  field_simp
  linear_combination -(z-e)^2 * E.equation.mp hx.1 - (x-e)^2 * E.equation.mp hz.1 -
    (x-z)^2 * he

private theorem flip_square {s t : ℚ} (hs : s ≠ 0) (ht : t ≠ 0)
    (he : IsSquare (s*t)) : IsSquare s ↔ IsSquare t := by
  constructor
  · intro h
    simpa [hs] using he.div h
  · intro h
    simpa [ht] using he.div h

theorem finite_point (he : P.xRep = ![x,1]) :
    ∃ (y : ℚ) (h : E.curve.Nonsingular x y), P = some x y h := by
  cases P with
  | zero => have : (0:ℚ) = 1 := congrFun he 1; contradiction
  | some z w h =>
    have hh : z=x := congrFun he 0
    subst z
    exact ⟨w,h,rfl⟩

theorem kummer (hp : E.Outer P) (hq : E.Outer Q)
    (he : P.xRep = ![x,1]) (hf : Q.xRep = ![z,1]) :
    E.Twice (P-Q) ↔ IsSquare (x*z) ∧ IsSquare ((x-E.C)*(z-E.C)) := by
  obtain ⟨y,hx,rfl⟩ := E.finite_point he
  obtain ⟨w,hz,rfl⟩ := E.finite_point hf
  by_cases hn : x = z
  · refine ⟨fun _ => by rw [hn]; exact ⟨.mul_self _,.mul_self _⟩,?_⟩
    intro _
    rcases (Point.X_eq_iff (h₁:=hx) (h₂:=hz)).mp hn with h|h
    · rw [h,sub_self]; exact ⟨0,E.outer_zero,zero_add _⟩
    · rw [h,sub_eq_add_neg]
      exact ⟨_,(E.outer_neg _).mpr hq,rfl⟩
  have hp' := (E.outer_some hx).mp hp
  have hq' := (E.outer_some hz).mp hq
  have hr := E.outer_sub hp hq
  have he' := E.chord_sub hx hz hn
  obtain ⟨u,hu,hu'⟩ := E.finite_point he'
  have ht := (E.outer_some hu).mp (hu' ▸ hr)
  have hb : (0:ℚ) < E.B := by exact_mod_cast E.pos
  have hC : (E.C:ℚ) < E.B := by exact_mod_cast E.large
  have h₀ : IsSquare (x*z*E.chord x y z (-w)) := by
    simpa using E.chord_square hx hz hn 0 (by ring)
  have h₁ := E.chord_square hx hz hn E.C (by ring)
  have h₂ := flip_square (mul_pos (hb.trans_le hp') (hb.trans_le hq')).ne'
    (hb.trans_le ht).ne' h₀
  have h₃ := flip_square (mul_pos (sub_pos.mpr (hC.trans_le hp'))
    (sub_pos.mpr (hC.trans_le hq'))).ne' (sub_pos.mpr (hC.trans_le ht)).ne' h₁
  rw [h₂,h₃]
  exact ⟨fun h => ⟨(E.square_of_twice he' h).1,(E.square_of_twice he' h).2.2⟩,
    fun h => E.halve hr he' h.1 (E.third_square hu ht h.1 h.2) h.2⟩

end Rudin.Elliptic.Split
