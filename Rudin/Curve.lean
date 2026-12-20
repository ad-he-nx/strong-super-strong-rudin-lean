/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Biquad
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section


/-! The curve is written in the shifted variable z, so the three
finite two-torsion points are at 0, C and B. Use 1/z at infinity. -/
namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable (E : Split)

def curve : Affine ℚ := ⟨0,-((E.B:ℚ)+E.C),0,(E.B:ℚ)*E.C,0⟩
abbrev Pt := E.curve.Point

def Outer (P : E.Pt) : Prop := E.B * P.xRep 1 ≤ P.xRep 0
noncomputable def ratio (P : E.Pt) := P.xRep 1 / P.xRep 0

theorem equation {x y : ℚ} : E.curve.Equation x y ↔
    y^2 = x*(x-E.B)*(x-E.C) := by
  rw [equation_iff]
  simp only [curve,zero_mul,add_zero]
  ring_nf

theorem smooth {x y : ℚ} (h : y^2 = x*(x-E.B)*(x-E.C)) :
    E.curve.Nonsingular x y := by
  rw [nonsingular_iff]
  refine ⟨E.equation.mpr h,?_⟩
  have hb : (0:ℚ) < E.B := by exact_mod_cast E.pos
  have hc : (0:ℚ) < E.C := by exact_mod_cast E.small
  have he : (E.C:ℚ) < E.B := by exact_mod_cast E.large
  simp only [curve,zero_mul,sub_zero]
  by_cases hy : y = 0
  · left
    rw [hy,zero_pow (by decide),eq_comm] at h
    rcases mul_eq_zero.mp h with h₁|h₁
    · rcases mul_eq_zero.mp h₁ with h₂|h₂
      · rw [h₂]
        nlinarith only [mul_pos hb hc]
      · rw [sub_eq_zero.mp h₂]
        nlinarith only [mul_lt_mul_of_pos_left he hb]
    · rw [sub_eq_zero.mp h₁]
      nlinarith only [mul_lt_mul_of_pos_left he hc]
  · right; intro heq; apply hy; linarith

@[simp] theorem outer_zero : E.Outer 0 := by simp [Outer]
@[simp] theorem outer_some {x y : ℚ} (h : E.curve.Nonsingular x y) :
    E.Outer (some x y h) ↔ E.B ≤ x := by simp [Outer]
@[simp] theorem outer_neg (P : E.Pt) : E.Outer (-P) ↔ E.Outer P := by simp [Outer]
@[simp] theorem ratio_zero : E.ratio 0 = 0 := by simp [ratio]
@[simp] theorem ratio_some {x y : ℚ} (h : E.curve.Nonsingular x y) :
    E.ratio (some x y h) = 1/x := by simp [ratio]
@[simp] theorem ratio_neg (P : E.Pt) : E.ratio (-P) = E.ratio P := by simp [ratio]

theorem ratio_range {P : E.Pt} (hp : E.Outer P) :
    0 ≤ E.ratio P ∧ E.B * E.ratio P ≤ 1 := by
  cases P with
  | zero => change 0 ≤ E.ratio 0 ∧ E.B * E.ratio 0 ≤ 1; simp
  | some x y h =>
    have hb : (0:ℚ) < E.B := by exact_mod_cast E.pos
    have hu := (E.outer_some h).mp hp
    have hx := hb.trans_le hu
    rw [ratio_some,mul_one_div,div_le_iff₀ hx,one_mul]
    exact ⟨by positivity,hu⟩

noncomputable def pack {P : E.Pt} (hp : E.Outer P) : E.Coord where
  u := (E.ratio P).den
  v := (E.ratio P).num
  up := by exact_mod_cast (E.ratio P).den_pos
  vp := Rat.num_nonneg.mpr (E.ratio_range hp).1
  outer := by
    have h := (E.ratio_range hp).2
    have hv := Rat.num_div_den (E.ratio P)
    have hd : (0:ℚ) < (E.ratio P).den := by exact_mod_cast (E.ratio P).den_pos
    rw [←hv,←mul_div_assoc,div_le_iff₀ hd,one_mul] at h
    exact_mod_cast h
  cop := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa [Int.gcd_def] using (E.ratio P).reduced.symm.gcd_eq_one

theorem encode {P : E.Pt} (hp : E.Outer P) :
    E.ratio P = ((E.pack hp).v:ℚ) / (E.pack hp).u := by
  simpa only [pack,Int.cast_natCast] using (Rat.num_div_den (E.ratio P)).symm

namespace Coord
variable {E}

theorem unique {x y : E.Coord} (he : x.v*y.u = y.v*x.u) : x = y := by
  have h₁ := x.cop.dvd_of_dvd_mul_left (show x.u ∣ x.v*y.u by rw [he]; exact dvd_mul_left _ _)
  have h₂ := y.cop.dvd_of_dvd_mul_left (show y.u ∣ y.v*x.u by rw [←he]; exact dvd_mul_left _ _)
  have hu := le_antisymm (Int.le_of_dvd y.up h₁) (Int.le_of_dvd x.up h₂)
  rw [hu] at he
  have hv := mul_right_cancel₀ y.up.ne' he
  cases x; cases y
  simp_all

end Coord

theorem pack_eq {P : E.Pt} (hp : E.Outer P) {z : E.Coord}
    (h : E.ratio P = (z.v:ℚ)/z.u) : E.pack hp = z := by
  have hx : (0:ℚ) < (E.pack hp).u := by exact_mod_cast (E.pack hp).up
  have hy : (0:ℚ) < z.u := by exact_mod_cast z.up
  have he := (div_eq_div_iff hx.ne' hy.ne').mp ((E.encode hp).symm.trans h)
  exact Coord.unique (by exact_mod_cast he)

theorem pack_zero : (E.pack E.outer_zero).u = 1 := by simp [pack]

end Rudin.Elliptic.Split
