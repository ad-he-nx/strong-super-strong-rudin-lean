/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Classes

@[expose] public section


/-! A two-descent for square values at the corners 0,i,j,i+j. The two
short sides can have any lengths i < j. -/
namespace Rudin.Corners
open Descent

def third (d e : ℕ) := d / d.gcd e * (e / d.gcd e)

private theorem next_sq {x y d a : ℕ} (ha : 0 < a) (hd : Squarefree d)
    (hx : a^2*d = x) (h : IsSquare (x*y)) : d ∣ y := by
  rw [← hx,mul_assoc] at h
  exact hd.dvd_of_isSquare_mul (cancel_sq ha h)

theorem split_classes {M N i j : ℕ} (hm : 0 < M) (hn : 0 < N)
    (hij : i < j) (hc : M.Coprime N) (h : IsSquare (M*N*(M+i^2*N)*(M+j^2*N))) :
    ∃ d e r s u t : ℕ, d ∣ i*j ∧ e ∣ i*(j^2-i^2) ∧ Squarefree d ∧ Squarefree e ∧
      M = d*r^2 ∧ N = s^2 ∧ M+i^2*N = e*u^2 ∧ M+j^2*N = third d e*t^2 := by
  let L := M+i^2*N
  let T := M+j^2*N
  have hn₁ : N.Coprime L := (Nat.coprime_add_mul_right_right _ _ _).mpr hc.symm
  have hn₂ : N.Coprime T := (Nat.coprime_add_mul_right_right _ _ _).mpr hc.symm
  obtain ⟨c,s,_,hs,hc',hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have cn : c ∣ N := ⟨s^2, by rw [← hc', mul_comm]⟩
  have he : c = 1 := by
    apply (Nat.Coprime.of_dvd_left cn ((hc.symm.mul_right hn₁).mul_right hn₂)).eq_one_of_dvd
    apply next_sq hs hf hc'
    convert h using 1
    unfold L T
    ring
  rw [he,mul_one] at hc'
  obtain ⟨d,r,_,hr,hd,fd⟩ := Nat.sq_mul_squarefree_of_pos hm
  obtain ⟨e,u,_,hu,he,fe⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < L by unfold L; positivity)
  have dm : d ∣ M := ⟨r^2, by rw [← hd, mul_comm]⟩
  have en : e ∣ L := ⟨u^2, by rw [← he, mul_comm]⟩
  have dLT : d ∣ L*T := by
    apply (Nat.Coprime.of_dvd_left dm hc).dvd_of_dvd_mul_left
    apply next_sq hr fd hd
    convert h using 1
    unfold L T
    ring
  have eMT : e ∣ M*T := by
    apply (Nat.Coprime.of_dvd_left en hn₁.symm).dvd_of_dvd_mul_left
    apply next_sq hu fe he
    convert h using 1
    unfold L T
    ring
  have dk : d ∣ i*j := by
    apply (fd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    apply ((Nat.Coprime.of_dvd_left dm hc).pow_right 2).dvd_of_dvd_mul_right
    have hg : M ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr dm
    have hx := ((hg.add_right (i^2*N)).mul (hg.add_right (j^2*N))).dvd_iff dvd_rfl
    rw [show (i*j)^2*N^2 = (0+i^2*N)*(0+j^2*N) by ring]
    exact hx.mp dLT
  have ek : e ∣ i*(j^2-i^2) := by
    have h₁ : e ∣ i^2*N*T := by
      have := dvd_mul_of_dvd_left en T
      unfold L at this
      rw [add_mul] at this
      exact (Nat.dvd_add_iff_right eMT).mpr this
    have h₂ : e ∣ i^2*(j^2-i^2) := by
      apply ((Nat.Coprime.of_dvd_left en hn₁.symm).pow_right 2).dvd_of_dvd_mul_right
      have heq : T = L+(j^2-i^2)*N := by
        unfold L T
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right N (Nat.pow_le_pow_left hij.le 2)
        omega
      rw [heq,mul_add] at h₁
      rw [show i^2*(j^2-i^2)*N^2 = i^2*N*((j^2-i^2)*N) by ring]
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right en _)).mpr h₁
    apply (fe.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [mul_pow,sq (j^2-i^2),← mul_assoc]
    exact dvd_mul_of_dvd_left h₂ _
  have g := Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero fd.ne_zero)
  have fde : Squarefree (third d e) := by
    apply (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd g)).mpr
    exact ⟨fd.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d e)),
      fe.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d e))⟩
  have hs' : IsSquare (third d e*T) := by
    apply cancel_sq g
    have : (d.gcd e)^2*third d e = d*e := by
      unfold third
      rw [sq,mul_mul_mul_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    rw [← mul_assoc,this]
    apply cancel_sq (by positivity : 0 < r*s*u)
    change IsSquare (M*N*L*T) at h
    rw [←he,←hd,←hc'] at h
    convert h using 1
    ring
  obtain ⟨t,ht⟩ := twice_sq fde hs' rfl
  exact ⟨d,e,r,s,u,t,dk,ek,fd,fe,by rw [← hd, mul_comm],hc'.symm,
    by change L = _; rw [← he, mul_comm],ht⟩

end Rudin.Corners
