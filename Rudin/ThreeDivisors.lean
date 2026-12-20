/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Classes
public import Rudin.TorsionCheck

@[expose] public section


/-! A class certificate involves just one divisor of each root difference.
The first divisor can be the entire gcd. -/
namespace Rudin.Elliptic.Split
open Rudin.Descent

theorem three_divisors {U V Y Z A B C : ℕ} (hu : 0 < U) (hv : 0 < V) (hy : 0 < Y)
    (hc : Nat.Coprime U V) (h₁ : U = Y+C*V) (h₂ : U = Z+B*V) (h₃ : Y = Z+A*V)
    (h : IsSquare (U*Y*Z*V)) :
    ∃ r s t x y z w : ℕ, r ∣ C ∧ s ∣ B ∧ t ∣ A ∧ U = r*s*x^2 ∧
      Y = r*t*y^2 ∧ Z = s*t*z^2 ∧ V = w^2 := by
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
  refine ⟨r,s,t,x,y,z,w,?_,?_,?_,?_,?_,hz,hd.symm⟩
  · apply (Nat.Coprime.of_dvd_left ru hc).dvd_of_dvd_mul_right
    exact (Nat.dvd_add_iff_right ry).mpr (h₁ ▸ ru)
  · apply (Nat.Coprime.of_dvd_left su hc).dvd_of_dvd_mul_right
    exact (Nat.dvd_add_iff_right sz).mpr (h₂ ▸ su)
  · apply (Nat.Coprime.of_dvd_left ty hY).dvd_of_dvd_mul_right
    exact (Nat.dvd_add_iff_right tz).mpr (h₃ ▸ ty)
  · rw [hl,←hs]; ring
  · rw [hm,←ht]; ring

end Rudin.Elliptic.Split
