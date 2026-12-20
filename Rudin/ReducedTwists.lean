/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Split
open Rudin.Descent

theorem reduced_divisors {U V Y Z A B C : ℕ} (hu : 0 < U) (hv : 0 < V) (hy : 0 < Y)
    (hc : Nat.Coprime U V) (h₁ : U = Y+C*V) (h₂ : U = Z+B*V) (h₃ : Y = Z+A*V)
    (h : IsSquare (U*Y*Z*V)) :
    ∃ r s t x y z w : ℕ, r ∣ C ∧ s ∣ B ∧ t ∣ A ∧ U = r*s*x^2 ∧
      Y = r*t*y^2 ∧ Z = s*t*z^2 ∧ V = w^2 ∧
      Squarefree r ∧ Squarefree s ∧ Squarefree t ∧ Nat.Coprime s t := by
  have hY : Nat.Coprime Y V := (Nat.coprime_add_mul_right_left _ _ _).mp (h₁ ▸ hc)
  have hZ : Nat.Coprime Z V := (Nat.coprime_add_mul_right_left _ _ _).mp (h₂ ▸ hc)
  obtain ⟨d,w,_,hw,hd,hfd⟩ := Nat.sq_mul_squarefree_of_pos hv
  have hd' : d = 1 := by
    apply (Nat.Coprime.of_dvd_left (show d ∣ V from ⟨w^2,by rw [←hd,mul_comm]⟩)
      ((hc.symm.mul_right hY.symm).mul_right hZ.symm)).eq_one_of_dvd
    apply hfd.dvd_of_isSquare_mul
    apply cancel_sq hw
    convert h using 1
    rw [←hd]
    ring
  rw [hd',mul_one] at hd
  obtain ⟨r,l,m,hr,hlm,hl,hm⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left Y hu)
  have hl' : 0 < l := Nat.pos_of_mul_pos_right (hl ▸ hu : 0 < l*r)
  have hm' : 0 < m := Nat.pos_of_mul_pos_right (hm ▸ hy : 0 < m*r)
  obtain ⟨s,x,_,hx,hs,hfs⟩ := Nat.sq_mul_squarefree_of_pos hl'
  obtain ⟨t,y,_,hy',ht,hft⟩ := Nat.sq_mul_squarefree_of_pos hm'
  have sl : s ∣ l := ⟨x^2,by rw [←hs,mul_comm]⟩
  have tm : t ∣ m := ⟨y^2,by rw [←ht,mul_comm]⟩
  have st := (Nat.squarefree_mul (Nat.Coprime.of_dvd sl tm hlm)).mpr ⟨hfs,hft⟩
  have sq : IsSquare (s*t*Z) := by
    apply cancel_sq (by positivity : 0 < x*y*r*w)
    convert h using 1
    rw [←hd,hl,hm,←hs,←ht]
    ring
  obtain ⟨z,hz⟩ := twice_sq st sq rfl
  have ru : r ∣ U := hl ▸ dvd_mul_left _ _
  have ry : r ∣ Y := hm ▸ dvd_mul_left _ _
  have su : s ∣ U := hl ▸ dvd_mul_of_dvd_left sl _
  have ty : t ∣ Y := hm ▸ dvd_mul_of_dvd_left tm _
  have sz : s ∣ Z := hz ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have tz : t ∣ Z := hz ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨p,g,_,_,hp,hfp⟩ := Nat.sq_mul_squarefree_of_pos hr
  have pr : p ∣ r := ⟨g^2,by rw [←hp,mul_comm]⟩
  refine ⟨p,s,t,x*g,y*g,z,w,pr.trans ?_,?_,?_,?_,?_,hz,hd.symm,hfp,hfs,hft,
    Nat.Coprime.of_dvd sl tm hlm⟩
  · apply (Nat.Coprime.of_dvd_left ru hc).dvd_of_dvd_mul_right
    exact (Nat.dvd_add_iff_right ry).mpr (h₁ ▸ ru)
  · apply (Nat.Coprime.of_dvd_left su hc).dvd_of_dvd_mul_right
    exact (Nat.dvd_add_iff_right sz).mpr (h₂ ▸ su)
  · apply (Nat.Coprime.of_dvd_left ty hY).dvd_of_dvd_mul_right
    exact (Nat.dvd_add_iff_right tz).mpr (h₃ ▸ ty)
  · rw [hl,←hs,←hp]; ring
  · rw [hm,←ht,←hp]; ring

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {P : E.Pt} {x : ℚ}

theorem reduced_twists (hp : E.Outer P) (hx : P.xRep = ![x,1]) :
    ∃ r s t : ℕ, r ∣ E.C.toNat ∧ s ∣ E.B.toNat ∧ t ∣ E.A.toNat ∧
      Squarefree r ∧ Squarefree s ∧ Squarefree t ∧ Nat.Coprime s t ∧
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
  obtain ⟨r,s,t,i,j,k,w,hr,hs,ht,hi,hj,hk,hw,fr,fs,ft,hst⟩ := reduced_divisors (by omega) (by omega)
    (by omega) hc' h₁ h₂ h₃ hh
  have hv : (v:ℚ) = w^2 := by
    have hv' : (v:ℤ) = (w:ℤ)^2 := by
      rw [←Int.toNat_of_nonneg hc.le,hw,Nat.cast_pow]
    exact_mod_cast hv'
  have he : (u:ℚ) = x*v := E.pack_finite hp hx
  have hv' : 0 < (v:ℚ) := by exact_mod_cast hc
  refine ⟨r,s,t,hr,hs,ht,fr,fs,ft,hst,⟨i,j,k,w,by rwa [←hi,←hw],by rwa [←hi,←hj,←hw],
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
