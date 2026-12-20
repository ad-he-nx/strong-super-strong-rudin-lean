/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Chain

@[expose] public section


/-! A direct polynomial certificate for the denominator loss in the
duplication formula. It avoids case analysis on valuations, including
the primes of bad reduction. -/
namespace Rudin.Elliptic

def F (B C u v : ℤ) := (u^2-B*C*v^2)^2
def K (B C u v : ℤ) := 4*u*v*(u-C*v)*(u-B*v)

private def G (p r t : ℤ) := p^2+r^2+t^2-2*p*r-2*r*t-2*p*t
private def H (p r t : ℤ) := -4*p^3+10*p^2*r+10*p^2*t-2*p*r^2-13*p*r*t-2*p*t^2+2*r^2*t+2*r*t^2

private theorem certificate (p r t : ℤ) :
    ((p-r)*(p-t)*(r-t))^2 =
      (p*r+p*t-r*t)^2 * G p r t + p*r*t * H p r t := by
  unfold G H
  ring

theorem bad_primes {A B C u v z : ℤ} (h : B-C = A) (hc : IsCoprime u v)
    (hf : z ∣ F B C u v) (hk : z ∣ K B C u v) :
    z ∣ 4*(A*B*C)^2 := by
  have he : IsCoprime (u^2-B*C*v^2) v := by
    obtain ⟨a,b,hab⟩ := (show IsCoprime (u^2) v from hc.pow_left)
    exact ⟨a,b+a*B*C*v,by linarith⟩
  have hv : IsCoprime z v := he.pow_left.of_isCoprime_of_dvd_left hf
  let r := u-C*v
  let t := u-B*v
  have hd : z ∣ 4*u*r*t := by
    apply hv.dvd_of_dvd_mul_right
    rw [show 4*u*r*t*v = K B C u v by unfold K r t; ring]
    exact hk
  apply (show IsCoprime z (v^6) from hv.pow_right).dvd_of_dvd_mul_right
  have h₁ : 4*(A*B*C)^2*v^6 = 4*((u-r)*(u-t)*(r-t))^2 := by
    rw [← h]
    unfold r t
    ring
  have h₂ : (u*r+u*t-r*t)^2 = F B C u v := by unfold F r t; ring
  rw [h₁,certificate,h₂,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hf _) _) (dvd_mul_of_dvd_left hd _)

theorem duplication_gcd {A B C u v : ℤ} (h : B-C = A) (hc : IsCoprime u v) :
    (Int.gcd (F B C u v) (K B C u v) : ℤ) ∣ 4*(A*B*C)^2 :=
  bad_primes h hc (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)

theorem duplicate_positive (B C u v : ℤ) :
    F B C u v - B * K B C u v = (u^2-2*B*u*v+B*C*v^2)^2 := by unfold F K; ring

theorem duplicate_at_generator (a b c : ℤ) :
    4*F (b*(c-a)) (c*(b-a)) (b*c) 1 =
    (4*b*(c-a)+(a+b-c)^2)*K (b*(c-a)) (c*(b-a)) (b*c) 1 := by
  unfold F K
  ring

end Rudin.Elliptic
