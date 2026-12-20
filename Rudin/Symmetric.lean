/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Descent
public import Rudin.Half

@[expose] public section


namespace Rudin.Descent

theorem no_twin {k A B : ℕ} (hk : k = 3 ∨ k = 5)
    (ha : 0 < A) (hb : 0 < B) (h : Twin k A B) : False := by
  induction B using Nat.strong_induction_on generalizing A with
  | h B ih =>
    obtain ⟨U,hu⟩ := h.1.exists_sq _
    obtain ⟨V,hv⟩ := h.2.exists_sq _
    obtain ⟨M,N,hm,hn,hc,hpt,hnb,hlo,hhi⟩ := half ha hb hk hu hv
    obtain ⟨r,s,u,t,hs,hc'⟩ := classes hm hn hk hc hpt
    have hs' : 0 < s := Nat.pos_of_ne_zero fun he => by simp [he] at hs; omega
    rw [hs] at hnb hc' hlo
    rcases hc' with ⟨hr,hu',hv'⟩|⟨e,z,hz,hr,hu',hv'⟩
    · have hr' : 0 < r := Nat.pos_of_ne_zero fun he => by simp [he] at hr; omega
      rw [hr] at hu' hv'
      exact ih s (by nlinarith) hr' hs' ⟨⟨u,by rw [hu',sq]⟩,⟨t,by rw [hv',sq]⟩⟩
    · rw [hr] at hlo hhi hu' hv'
      have hl := Nat.lt_of_mul_lt_mul_left hlo
      obtain ⟨H,hH⟩ := Nat.exists_eq_add_of_le hl.le
      obtain ⟨x,y,hx,hy,hsmall,hxy⟩ :=
        translate (by omega : 0 < k) hs' (by omega : 0 < H) hz (hH.trans (add_comm _ _))
          hu' hv' (show H < B^2 by have := Nat.lt_of_mul_lt_mul_left hhi; omega)
      exact ih y hsmall hx hy hxy

/- Two equal differences of squares, separated by k times the difference,
give simultaneous Pythagorean triples. -/
set_option maxHeartbeats 1500000 in
theorem no_symmetric_nat {k w x y z d : ℕ} (hk : k = 3 ∨ k = 5) (hd : 0 < d)
    (hx : x^2 = w^2+d) (hy : y^2 = w^2+k*d) (hz : z^2 = x^2+k*d) : False := by
  have hwx : w < x := by nlinarith
  have hxy : x < y := by nlinarith [Nat.mul_le_mul_right d (show 2 ≤ k by omega)]
  have hyz : y < z := by nlinarith
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hwx.le
  let p := x+w
  let s := z+y
  have hr' : 0 < r := by omega
  have hp : 0 < p := by unfold p; omega
  have hps : p < s := by unfold p s; omega
  have hs : 0 < s := by omega
  have hprd : p*r = d := by unfold p; rw [hr] at hx ⊢; linarith
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left hps.le 2)
  have ha : 0 < A := by nlinarith
  have hcross : A*(s^2+r^2) = 2*s*r*(2*k*p*s) + 2*A*r^2 := by
    have h₁ : s^2*(2*(z^2+y^2)) = s^4+d^2 := by
      have hh : z^2 = y^2+d := by omega
      unfold s
      have hhh : z^4 = (y^2+d)^2 := by rw [← hh]; ring
      have hh4 : z^2*y^2 = (y^2+d)*y^2 := by rw [hh]
      linarith only [hhh,hh4]
    have h₂ : p^2+r^2+4*k*d = 2*(z^2+y^2) := by
      unfold p
      rw [hr] at hx hz ⊢
      linarith
    have h₃ : p^2*r^2 = d^2 := by rw [← mul_pow,hprd]
    have h₄ : (p^2+A)*r^2 = s^2*r^2 := by rw [← hA]
    have h₅ : (p^2+A)*s^2 = s^4 := by rw [← hA]; ring
    rw [← h₂] at h₁
    rw [← hprd] at h₁
    linarith only [h₁,h₄,h₅]
  have hU : A^2+(2*p*s)^2 = (s^2+p^2)^2 := by rw [show (2*p*s)^2 = 4*p^2*s^2 by ring,hA]; ring
  have hV : (A*(2*s*r))^2 + k^2*(2*p*s*(2*s*r))^2 = (A*(s^2+r^2))^2 := by
    have h₁ : A*s^2 = 2*s*r*(2*k*p*s)+A*r^2 := by linarith
    have h₂ : (A*(2*s*r))^2 = 4*(A*s^2)*(A*r^2) := by ring
    rw [h₂,h₁,hcross]; ring
  apply no_twin hk (by positivity : 0 < A*(2*s*r)) (by positivity : 0 < 2*p*s*(2*s*r))
  exact ⟨⟨(s^2+p^2)*(2*s*r),by linear_combination (2*s*r)^2*hU⟩,
    ⟨A*(s^2+r^2),by rw [hV,sq]⟩⟩

end Rudin.Descent
