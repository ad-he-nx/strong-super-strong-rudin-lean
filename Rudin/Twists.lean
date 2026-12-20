/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ThreeDivisors

@[expose] public section


/-! Primitive rational points give integral solutions to one of a finite
list of systems of diagonal quadrics. -/
namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {P : E.Pt} {x : ℚ}

theorem packed_square (hp : E.Outer P) (hx : P.xRep = ![x,1]) :
    let z := E.pack hp
    IsSquare (z.u*(z.u-E.C*z.v)*(z.u-E.B*z.v)*z.v) := by
  obtain ⟨y,h,_⟩ := E.finite_point hx
  dsimp only
  rw [←Rat.isSquare_intCast_iff]
  push_cast
  rw [E.pack_finite hp hx]
  refine ⟨y*(E.pack hp).v^2,?_⟩
  rw [←sq,mul_pow,E.equation.mp h.1]
  ring

def Soluble (d e f : ℕ) : Prop :=
  ∃ x y z w : ℕ, Nat.Coprime (d*x^2) (w^2) ∧
    d*x^2 = e*y^2+E.C.toNat*w^2 ∧ d*x^2 = f*z^2+E.B.toNat*w^2

/-- The factor d or e represents the corresponding rational square class.
No squarefree normalization of d or e is needed. -/
theorem twists (hp : E.Outer P) (hx : P.xRep = ![x,1]) :
    ∃ r s t : ℕ, r ∣ E.C.toNat ∧ s ∣ E.B.toNat ∧ t ∣ E.A.toNat ∧
      E.Soluble (r*s) (r*t) (s*t) ∧
      IsSquare (x*((r*s:ℕ):ℚ)) ∧ IsSquare ((x-E.C)*((r*t:ℕ):ℚ)) := by
  let u := (E.pack hp).u
  let v := (E.pack hp).v
  let y := u-E.C*v
  let z := u-E.B*v
  have hc : 0 < v := E.finite_rep_pos hp hx
  have hu : 0 < u := (E.pack hp).up
  have hz : 0 ≤ z := sub_nonneg.mpr (E.pack hp).outer
  have hy : 0 < y := sub_pos.mpr
    ((mul_lt_mul_of_pos_right E.large hc).trans_le (E.pack hp).outer)
  have hc' : Nat.Coprime u.toNat v.toNat := by
    have he := Int.isCoprime_iff_gcd_eq_one.mp (E.pack hp).cop
    change Int.gcd u v = 1 at he
    rw [Int.gcd_def,show u.natAbs = u.toNat by omega,show v.natAbs = v.toNat by omega] at he
    exact he
  have hh : IsSquare (u.toNat*y.toNat*z.toNat*v.toNat) := by
    rw [←Int.isSquare_natCast_iff]
    push_cast
    rw [Int.toNat_of_nonneg hu.le,Int.toNat_of_nonneg hy.le,Int.toNat_of_nonneg hz,
      Int.toNat_of_nonneg hc.le]
    exact E.packed_square hp hx
  have h₁ : u.toNat = y.toNat+E.C.toNat*v.toNat := by
    rw [←Int.toNat_mul E.small.le hc.le]
    have hpos := mul_pos E.small hc
    have : y+E.C*v = u := sub_add_cancel _ _
    omega
  have h₂ : u.toNat = z.toNat+E.B.toNat*v.toNat := by
    rw [←Int.toNat_mul E.pos.le hc.le]
    have hpos := mul_pos E.pos hc
    have : z+E.B*v = u := sub_add_cancel _ _
    omega
  have h₃ : y.toNat = z.toNat+E.A.toNat*v.toNat := by
    rw [←Int.toNat_mul E.left.le hc.le]
    have he : y = z+E.A*v := by unfold y z A; ring
    have := mul_pos E.left hc
    omega
  obtain ⟨r,s,t,i,j,k,w,hr,hs,ht,hi,hj,hk,hw⟩ := three_divisors (by omega) (by omega)
    (by omega) hc' h₁ h₂ h₃ hh
  have hv : (v:ℚ) = w^2 := by
    have hv' : (v:ℤ) = (w:ℤ)^2 := by
      rw [←Int.toNat_of_nonneg hc.le,hw,Nat.cast_pow]
    exact_mod_cast hv'
  have he : (u:ℚ) = x*v := E.pack_finite hp hx
  have hv' : 0 < (v:ℚ) := by exact_mod_cast hc
  refine ⟨r,s,t,hr,hs,ht,⟨i,j,k,w,by rwa [←hi,←hw],by rwa [←hi,←hj,←hw],
    by rwa [←hi,←hk,←hw]⟩,?_,?_⟩
  · have hi' : (u:ℚ) = ((r*s:ℕ):ℚ)*i^2 := by
      have hh' : (u:ℤ) = ((r*s:ℕ):ℤ)*i^2 := by
        rw [←Int.toNat_of_nonneg hu.le,hi,Nat.cast_mul,Nat.cast_pow]
      exact_mod_cast hh'
    rw [show x*((r*s:ℕ):ℚ) = (((r*s:ℕ):ℚ)*i)^2/v by
      rw [eq_div_iff hv'.ne']; linarith only [congrArg (fun q => ((r*s:ℕ):ℚ)*q) (he.symm.trans hi')],hv]
    exact (IsSquare.sq _).div (IsSquare.sq _)
  · have hj' : (y:ℚ) = ((r*t:ℕ):ℚ)*j^2 := by
      have hh' : (y:ℤ) = ((r*t:ℕ):ℤ)*j^2 := by
        rw [←Int.toNat_of_nonneg hy.le,hj,Nat.cast_mul,Nat.cast_pow]
      exact_mod_cast hh'
    have he' : (y:ℚ) = (x-E.C)*v := by unfold y; push_cast; rw [he,sub_mul]
    rw [show (x-E.C)*((r*t:ℕ):ℚ) = (((r*t:ℕ):ℚ)*j)^2/v by
      rw [eq_div_iff hv'.ne']; linarith only [congrArg (fun q => ((r*t:ℕ):ℚ)*q) (he'.symm.trans hj')],hv]
    exact (IsSquare.sq _).div (IsSquare.sq _)

end Rudin.Elliptic.Split
