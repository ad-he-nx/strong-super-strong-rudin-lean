/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Duplication

@[expose] public section


/-! Primitive homogeneous coordinates for the outer real component
z = x+B, including the point at infinity. Duplication is total here. -/
namespace Rudin.Elliptic

structure Split where
  B : ℤ
  C : ℤ
  small : 0 < C
  large : C < B

namespace Split

variable (E : Split)

def A := E.B - E.C
theorem pos : 0 < E.B := E.small.trans E.large
theorem left : 0 < E.A := sub_pos.mpr E.large

structure Coord (E : Split) where
  u : ℤ
  v : ℤ
  up : 0 < u
  vp : 0 ≤ v
  outer : E.B*v ≤ u
  cop : IsCoprime u v

def reduce (u v : ℤ) (hu : 0 < u) (hv : 0 ≤ v) (ho : E.B*v ≤ u) : E.Coord where
  u := u / Int.gcd u v
  v := v / Int.gcd u v
  up := by
    have hg : (0:ℤ) < Int.gcd u v := by exact_mod_cast Int.gcd_pos_of_ne_zero_left v hu.ne'
    exact pos_of_mul_pos_left (by rw [Int.ediv_mul_cancel (Int.gcd_dvd_left u v)]; exact hu) hg.le
  vp := Int.ediv_nonneg hv (Int.natCast_nonneg _)
  outer := by
    have hg : (0:ℤ) < Int.gcd u v := by exact_mod_cast Int.gcd_pos_of_ne_zero_left v hu.ne'
    apply le_of_mul_le_mul_right _ hg
    rw [mul_assoc,Int.ediv_mul_cancel (Int.gcd_dvd_right u v),Int.ediv_mul_cancel (Int.gcd_dvd_left u v)]
    exact ho
  cop := by
    obtain ⟨x,y,hc,he,hf⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left v hu.ne')
    have hg : (0:ℤ) < Int.gcd u v := by exact_mod_cast Int.gcd_pos_of_ne_zero_left v hu.ne'
    have h₁ : u/Int.gcd u v = x := by
      apply mul_right_cancel₀ hg.ne'
      rw [Int.ediv_mul_cancel (Int.gcd_dvd_left u v)]
      exact he
    have h₂ : v/Int.gcd u v = y := by
      apply mul_right_cancel₀ hg.ne'
      rw [Int.ediv_mul_cancel (Int.gcd_dvd_right u v)]
      exact hf
    rw [h₁,h₂]
    exact Int.isCoprime_iff_gcd_eq_one.mpr hc

theorem reduce_num {u v : ℤ} (hu : 0 < u) (hv : 0 ≤ v) (ho : E.B*v ≤ u) :
    (E.reduce u v hu hv ho).u * (Int.gcd u v:ℤ) = u :=
  Int.ediv_mul_cancel (Int.gcd_dvd_left u v)

theorem reduce_den {u v : ℤ} (hu : 0 < u) (hv : 0 ≤ v) (ho : E.B*v ≤ u) :
    (E.reduce u v hu hv ho).v * (Int.gcd u v:ℤ) = v :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right u v)

theorem reduce_cross {u v : ℤ} (hu : 0 < u) (hv : 0 ≤ v) (ho : E.B*v ≤ u) :
    (E.reduce u v hu hv ho).u * v = u * (E.reduce u v hu hv ho).v := by
  have hg : (0:ℤ) < Int.gcd u v := by exact_mod_cast Int.gcd_pos_of_ne_zero_left v hu.ne'
  apply mul_right_cancel₀ hg.ne'
  linarith only [congrArg (fun x => v*x) (E.reduce_num hu hv ho),congrArg (fun x => u*x) (E.reduce_den hu hv ho)]

namespace Coord
variable {E} (z : E.Coord)
def f := F E.B E.C z.u z.v
def k := K E.B E.C z.u z.v
def gcd := (Int.gcd z.f z.k:ℤ)

theorem det : 0 < z.u^2-E.B*E.C*z.v^2 ∧ E.A*z.u^2 ≤ E.B*(z.u^2-E.B*E.C*z.v^2) := by
  have hv := z.vp
  have hb := E.pos
  have hc := E.small
  have hw := pow_le_pow_left₀ (mul_nonneg hb.le hv) z.outer 2
  have he : E.A*z.u^2 ≤ E.B*(z.u^2-E.B*E.C*z.v^2) := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hw hc.le]
  have hi := mul_pos E.left (pow_pos z.up 2)
  exact ⟨pos_of_mul_pos_right (hi.trans_le he) hb.le,he⟩

theorem fp : 0 < z.f := pow_pos z.det.1 2
theorem kp : 0 ≤ z.k := by
  have hu := z.up
  have hv := z.vp
  have hb := sub_nonneg.mpr z.outer
  have hc := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right E.large.le hv).trans z.outer)
  unfold k K
  positivity

theorem fo : E.B*z.k ≤ z.f := by
  unfold k f
  apply sub_nonneg.mp
  rw [duplicate_positive]
  exact sq_nonneg _

def double := E.reduce z.f z.k z.fp z.kp z.fo

theorem num : z.double.u * z.gcd = z.f := E.reduce_num z.fp z.kp z.fo
theorem den : z.double.v * z.gcd = z.k := E.reduce_den z.fp z.kp z.fo
theorem cross : z.double.u * z.k = z.f * z.double.v := E.reduce_cross z.fp z.kp z.fo

theorem gd : z.gcd ∣ 4*(E.A*E.B*E.C)^2 := duplication_gcd rfl z.cop

theorem gp : 0 < z.gcd := by
  unfold gcd
  exact_mod_cast Int.gcd_pos_of_ne_zero_left z.k z.fp.ne'

end Coord
end Split
end Rudin.Elliptic
