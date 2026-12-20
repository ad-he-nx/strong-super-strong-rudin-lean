/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Integral

@[expose] public section


/-! A normalized quartet 0, a, b, c and its associated elliptic
curve. The shifted abscissa of the distinguished point is b c. -/
namespace Rudin.Elliptic
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

structure Pattern where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0 < a
  hab : a < b
  hbc : b < c

namespace Pattern
variable (p : Pattern)

theorem hb : 0 < p.b := p.ha.trans p.hab
theorem hc : 0 < p.c := p.hb.trans p.hbc

def E : Split where
  B := p.b*(p.c-p.a)
  C := p.c*(p.b-p.a)
  small := mul_pos p.hc (sub_pos.mpr p.hab)
  large := by linarith only [mul_pos p.ha (sub_pos.mpr p.hbc)]

theorem A_eq : p.E.A = p.a*(p.c-p.b) := by unfold Split.A E; dsimp; ring
theorem B_eq : p.E.B = p.b*(p.c-p.a) := rfl
theorem C_eq : p.E.C = p.c*(p.b-p.a) := rfl
theorem B_le : p.E.B ≤ p.c^2 := by
  have hh := p.hb
  rw [B_eq]
  nlinarith only [mul_pos p.ha hh,mul_lt_mul_of_pos_right p.hbc p.hc]

def base := p.b*p.c
def scale := p.a*p.b*p.c
theorem base_pos : 0 < p.base := mul_pos p.hb p.hc
theorem scale_pos : 0 < p.scale := mul_pos (mul_pos p.ha p.hb) p.hc
theorem base_gt : p.E.B < p.base := by
  rw [B_eq,base]
  linarith only [mul_pos p.ha p.hb]

theorem distinguished : p.E.curve.Nonsingular p.base p.scale := by
  apply p.E.smooth
  rw [B_eq,C_eq,base,scale]
  push_cast
  ring

def P : p.E.Pt := some _ _ p.distinguished

theorem outer_P : p.E.Outer p.P :=
  (p.E.outer_some p.distinguished).mpr (by exact_mod_cast p.base_gt.le)

theorem rep_P : p.P.xRep = ![(p.base:ℚ),1] := rfl
theorem P_nonzero : p.P ≠ 0 := some_ne_zero p.distinguished

def z₀ : p.E.Coord := ⟨p.base,1,p.base_pos,le_rfl.trans zero_le_one,
  by rw [mul_one]; exact p.base_gt.le, isCoprime_one_right⟩

theorem pack_P : p.E.pack p.outer_P = p.z₀ := by
  apply p.E.pack_eq
  unfold P
  rw [Split.ratio_some]
  rfl

theorem twice_den : 0 < p.z₀.k := by
  have h₁ := sub_pos.mpr p.base_gt
  have h₂ := sub_pos.mpr (p.E.large.trans p.base_gt)
  have := p.base_pos
  change 0 < K p.E.B p.E.C p.base 1
  unfold K
  simp only [mul_one]
  positivity

theorem twice_num : 4*p.z₀.f = (p.b+p.c-p.a)^2*p.z₀.k := by
  change 4*F (p.b*(p.c-p.a)) (p.c*(p.b-p.a)) (p.b*p.c) 1 =
    (p.b+p.c-p.a)^2*K (p.b*(p.c-p.a)) (p.c*(p.b-p.a)) (p.b*p.c) 1
  rw [duplicate_at_generator]
  ring

theorem double_bound : p.z₀.double.u ≤ (p.b+p.c-p.a)^2 := by
  have he : 4*p.z₀.double.u = (p.b+p.c-p.a)^2*p.z₀.double.v := by
    apply mul_right_cancel₀ p.z₀.gp.ne'
    rw [mul_assoc,mul_assoc,p.z₀.num,p.z₀.den]
    exact p.twice_num
  have hd : p.z₀.double.u ∣ (p.b+p.c-p.a)^2*p.z₀.double.v := by
    rw [← he]; exact dvd_mul_left _ _
  have hp : 0 < p.b+p.c-p.a := by have := p.hab; have := p.hc; omega
  exact Int.le_of_dvd (by positivity) (p.z₀.double.cop.dvd_of_dvd_mul_right hd)

end Pattern
end Rudin.Elliptic
