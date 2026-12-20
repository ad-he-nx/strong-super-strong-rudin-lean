/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Pattern

@[expose] public section


namespace Rudin.Elliptic
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- t is the signed step times the scale of the offsets. -/
structure Frame (p : Pattern) where
  V : ℤ
  t : ℤ
  vp : 0 < V
  tn : t ≠ 0
  last : 0 < V+p.c*t
  sq₀ : IsSquare V
  sq₁ : IsSquare (V+p.a*t)
  sq₂ : IsSquare (V+p.b*t)
  sq₃ : IsSquare (V+p.c*t)

namespace Frame
variable {p : Pattern} (f : Frame p)

def U := p.base*(f.V+p.a*f.t)
def Z : ℚ := f.U / (f.V:ℚ)

theorem U_eq : f.U = p.base*f.V + p.scale*f.t := by
  unfold U Pattern.scale Pattern.base
  ring

theorem affine : f.Z = p.base + p.scale*((f.t:ℚ)/f.V) := by
  have hp := f.vp
  unfold Z
  rw [U_eq]
  push_cast
  field_simp

theorem diff_B : f.U - p.E.B*f.V = p.a*p.b*(f.V+p.c*f.t) := by
  unfold U Pattern.base
  rw [p.B_eq]
  ring

theorem diff_C : f.U - p.E.C*f.V = p.a*p.c*(f.V+p.b*f.t) := by
  unfold U Pattern.base
  rw [p.C_eq]
  ring

theorem outer : p.E.B*f.V < f.U := sub_pos.mp (by
  rw [f.diff_B]; exact mul_pos (mul_pos p.ha p.hb) f.last)

theorem up : 0 < f.U := (mul_pos p.E.pos f.vp).trans f.outer

theorem above : p.E.B < f.Z := by
  have hv : (0:ℚ) < f.V := by exact_mod_cast f.vp
  rw [Z,lt_div_iff₀ hv]
  exact_mod_cast f.outer

theorem distinct : f.Z ≠ (p.base:ℚ) := by
  rw [affine]
  have ha : (0:ℚ) < p.scale := by exact_mod_cast p.scale_pos
  have ht : (f.t:ℚ) ≠ 0 := by exact_mod_cast f.tn
  have hv : (0:ℚ) < f.V := by exact_mod_cast f.vp
  exact ne_of_apply_ne (fun x : ℚ => x-p.base)
    (by rw [add_sub_cancel_left,sub_self]; exact mul_ne_zero ha.ne' (div_ne_zero ht hv.ne'))

theorem factors :
    f.U*(f.U-p.E.B*f.V)*(f.U-p.E.C*f.V) =
    p.scale^2*(f.V+p.a*f.t)*(f.V+p.b*f.t)*(f.V+p.c*f.t) := by
  rw [f.diff_B,f.diff_C]
  unfold U Pattern.scale Pattern.base
  ring

theorem exists_y : ∃ y : ℚ, p.E.curve.Nonsingular f.Z y := by
  obtain ⟨x₀,h₀⟩ := f.sq₀
  obtain ⟨x₁,h₁⟩ := f.sq₁
  obtain ⟨x₂,h₂⟩ := f.sq₂
  obtain ⟨x₃,h₃⟩ := f.sq₃
  have he : f.U*(f.U-p.E.B*f.V)*(f.U-p.E.C*f.V)*f.V = (p.scale*x₀*x₁*x₂*x₃)^2 := by
    rw [f.factors,h₁,h₂,h₃,h₀]
    ring
  let y := p.scale*x₀*x₁*x₂*x₃
  have h : (f.U:ℚ)*(f.U-p.E.B*(f.V:ℚ))*(f.U-p.E.C*(f.V:ℚ))*f.V = (y:ℚ)^2 := by
    exact_mod_cast he
  refine ⟨(y:ℚ)/(f.V:ℚ)^2,p.E.smooth ?_⟩
  have hV := f.vp
  unfold Z
  field_simp
  linarith only [h]

noncomputable def Q : p.E.Pt := some f.Z _ f.exists_y.choose_spec
theorem rep : f.Q.xRep = ![f.Z,1] := rfl
theorem Q_outer : p.E.Outer f.Q := (p.E.outer_some _).mpr f.above.le

theorem different : f.Q ≠ p.P ∧ f.Q ≠ -p.P := by
  have he : f.Q.xRep ≠ p.P.xRep := by
    intro h
    exact f.distinct (congrFun h 0)
  rw [Ne,Point.xRep_eq_xRep_iff,not_or] at he
  exact he

def z : p.E.Coord := p.E.reduce f.U f.V f.up f.vp.le f.outer.le

theorem pack : p.E.pack f.Q_outer = f.z := by
  apply p.E.pack_eq
  have h₀ : (0:ℚ) < f.U := by exact_mod_cast f.up
  have h₁ : (0:ℚ) < f.z.u := by exact_mod_cast f.z.up
  rw [Split.ratio,f.rep]
  change 1 / ((f.U:ℚ)/f.V) = (f.z.v:ℚ)/f.z.u
  rw [one_div,inv_div,div_eq_div_iff h₀.ne' h₁.ne',mul_comm,mul_comm _ (f.U:ℚ)]
  exact_mod_cast p.E.reduce_cross f.up f.vp.le f.outer.le

end Frame
end Rudin.Elliptic
