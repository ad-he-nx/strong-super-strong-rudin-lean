/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Kummer
public import Rudin.Frame

@[expose] public section


namespace Rudin.Elliptic
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

namespace Split
variable (E : Split)

/-- The only finite two-torsion point on the outer component. -/
def tors : E.Pt := some E.B 0 (E.smooth (by ring))

theorem tors_outer : E.Outer E.tors := by rw [tors,outer_some]
theorem tors_rep : E.tors.xRep = ![(E.B:ℚ),1] := rfl
theorem tors_ne : E.tors ≠ 0 := Point.some_ne_zero _
theorem tors_double : E.tors+E.tors = 0 := by
  unfold tors
  apply add_self_of_Y_eq
  simp [negY,curve]

theorem two_torsion {P : E.Pt} (hp : E.Outer P) (he : P+P = 0) : P = 0 ∨ P = E.tors := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    have hu := (E.outer_some h).mp hp
    have hx : (0:ℚ) < E.B := by exact_mod_cast E.pos
    have hc : (E.C:ℚ) < E.B := by exact_mod_cast E.large
    have hy : y = 0 := by
      by_contra hn
      have hh := E.tangent_rep h hn
      rw [he] at hh
      have : (0:ℚ) = 1 := congrFun hh 1
      contradiction
    have hh := E.equation.mp h.1
    rw [hy,zero_pow (by decide),eq_comm] at hh
    have hx' := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hh).resolve_right (sub_pos.mpr (hc.trans_le hu)).ne')).resolve_left
        (hx.trans_le hu).ne')
    subst x y
    rfl

end Split

namespace Frame
variable {p : Pattern} (f : Frame p)

theorem same_class : p.E.Twice (f.Q-p.P) := by
  apply (p.E.kummer f.Q_outer p.outer_P f.rep p.rep_P).mpr
  have ha := IsSquare.map (Int.castRingHom ℚ) f.sq₁
  have hb := IsSquare.map (Int.castRingHom ℚ) f.sq₂
  have hv := IsSquare.map (Int.castRingHom ℚ) f.sq₀
  simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_mul] at ha hb hv
  constructor
  · have hh : f.Z*p.base = (p.base:ℚ)^2*((f.V+p.a*f.t:ℤ):ℚ)/f.V := by
      unfold Z U
      push_cast
      ring
    rw [hh]
    push_cast
    exact ((IsSquare.sq _).mul ha).div hv
  · have hh : (f.Z-p.E.C)*((p.base:ℚ)-p.E.C) =
        (p.a*p.c:ℚ)^2*((f.V+p.b*f.t:ℤ):ℚ)/f.V := by
      rw [f.affine,p.C_eq,Pattern.scale,Pattern.base]
      push_cast
      have := f.vp
      field_simp
      ring
    rw [hh]
    push_cast
    exact ((IsSquare.sq _).mul hb).div hv

end Frame

namespace Pattern
variable (p : Pattern)

theorem P_not_two : p.P+p.P ≠ 0 := by
  intro he
  rcases p.E.two_torsion p.outer_P he with h|h
  · exact p.P_nonzero h
  have hh : (p.base:ℚ) = p.E.B := congrFun (congrArg Point.xRep h) 0
  exact p.base_gt.ne (by exact_mod_cast hh.symm)

theorem P_double_test :
    p.E.Twice p.P ↔ IsSquare (p.b*p.c:ℚ) ∧ IsSquare (p.a*p.c:ℚ) := by
  have h₀ : (p.base:ℚ) = p.b*p.c := by simp [base]
  have h₁ : (p.base:ℚ)-p.E.C = p.a*p.c := by rw [base,C_eq]; push_cast; ring
  rw [← h₀,← h₁]
  constructor
  · intro h
    have he := p.E.square_of_twice p.rep_P h
    exact ⟨he.1,he.2.2⟩
  · rintro ⟨hx,hy⟩
    exact p.E.halve p.outer_P p.rep_P hx (p.E.third_square p.distinguished
      (by exact_mod_cast p.base_gt.le) hx hy) hy

theorem P_tors_test :
    p.E.Twice (p.P-p.E.tors) ↔
      IsSquare (p.c*(p.c-p.a):ℚ) ∧ IsSquare (p.c*(p.c-p.b):ℚ) := by
  rw [p.E.kummer p.outer_P p.E.tors_outer p.rep_P p.E.tors_rep]
  have h₁ : (p.base:ℚ)*p.E.B = (p.b:ℚ)^2*(p.c*(p.c-p.a)) := by
    rw [base,B_eq]; push_cast; ring
  have h₂ : ((p.base:ℚ)-p.E.C)*(p.E.B-p.E.C:ℚ) = (p.a:ℚ)^2*(p.c*(p.c-p.b)) := by
    rw [base,B_eq,C_eq]; push_cast; ring
  have red {u v : ℚ} (hu : 0 < u) : IsSquare (u^2*v) ↔ IsSquare v :=
    ⟨fun h => by simpa [hu.ne'] using h.div (IsSquare.sq u), fun h => (IsSquare.sq u).mul h⟩
  rw [h₁,h₂,red (by exact_mod_cast p.hb),red (by exact_mod_cast p.ha)]

end Pattern
end Rudin.Elliptic
