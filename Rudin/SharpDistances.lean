/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! A sharper five-point Vandermonde inequality. The middle two gaps
are grouped together. With equal outer gaps and equal inner gaps the
resulting one-variable bound is exact on the real interval. -/
namespace Rudin.Distances

/-- All ten positive distances between five ordered points of gaps a,b,c,d. -/
def ten (a b c d : ℕ) :=
  (a*d)*(b*c)*((a+b)*(c+d))*((a+b+c)*(b+c+d))*(b+c)*(a+b+c+d)

private theorem pair (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
  have hh : (4:ℤ)*(x*y:ℤ) ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  exact_mod_cast hh

private theorem weighted (x y : ℕ) : 7^7*x^3*y^4 ≤ 3^3*4^4*(x+y)^7 := by
  have H (X Y : ℤ) (hx : 0 ≤ X) (hy : 0 ≤ Y) : 7^7*X^3*Y^4 ≤ 3^3*4^4*(X+Y)^7 := by
    have he : 3^3*4^4*(X+Y)^7 - 7^7*X^3*Y^4 =
        (4*X-3*Y)^2*(432*X^5 + 3672*X^4*Y + 14337*X^3*Y^2 + 34560*X^2*Y^3 +
          7424*X*Y^4 + 768*Y^5) := by ring
    rw [←sub_nonneg,he]
    positivity
  exact_mod_cast H x y (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
private theorem grouped (a b c d : ℕ) :
    256*ten a b c d ≤ (b+c)^3*((a+d)*(a+b+c+d+(b+c)))^2 * (a+b+c+d)^3 := by
  have H (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ w z D u : ℕ)
      (h₁ : 4*(x₁*x₂) ≤ w^2) (h₂ : 4*(x₃*x₄) ≤ u^2)
      (h₃ : 4*(x₅*x₆) ≤ D^2) (h₄ : 4*(x₇*x₈) ≤ z^2) :
      256*((x₁*x₂)*(x₃*x₄)*(x₅*x₆)*(x₇*x₈)*u*D) ≤ u^3*(w*z)^2*D^3 := by
    have hh := Nat.mul_le_mul_right (u*D)
      (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃ h₄))
    convert hh using 1 <;> ring
  exact H a d b c (a+b) (c+d) (a+b+c) (b+c+d) (a+d) (a+b+c+d+(b+c)) (a+b+c+d) (b+c)
    (pair _ _) (pair _ _) (by rw [show a+b+c+d=a+b+(c+d) by ring]; exact pair _ _)
    (by rw [show a+b+c+d+(b+c) = (a+b+c)+(b+c+d) by ring]; exact pair _ _)

theorem sharp (a b c d : ℕ) :
    7^7*2^8*ten a b c d ^ 2 ≤ 3^3*(a+b+c+d)^20 := by
  let u := b+c
  let D := a+b+c+d
  let y := (a+d)*(D+u)
  have he : u^2 + y = D^2 := by unfold y D u; ring
  have hh : 256 * ten a b c d ≤ u^3*y^2*D^3 := grouped a b c d
  have aux (u y D P : ℕ) (he : u^2 + y = D^2) (hh : 256*P ≤ u^3*y^2*D^3) :
      7^7*2^8*P^2 ≤ 3^3*D^20 := by
    have hw := weighted (u^2) y
    rw [he] at hw
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
    calc
      _ = 7^7*(256*P)^2 := by ring
      _ ≤ 7^7*(u^3*y^2*D^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)
      _ = 7^7*(u^2)^3*y^4*D^6 := by ring
      _ ≤ 3^3*4^4*(D^2)^7*D^6 := Nat.mul_le_mul_right _ hw
      _ = _ := by ring
  exact aux u y D _ he hh

/-- One point on one side of the center and three on the other. -/
theorem one_three (x y : ℕ) : 256*(x*y^3) ≤ 27*(x+y)^4 := by
  have H (X Y : ℤ) (hx : 0 ≤ X) (hy : 0 ≤ Y) : 256*(X*Y^3) ≤ 27*(X+Y)^4 := by
    have he : 27*(X+Y)^4 - 256*(X*Y^3) =
        (3*X-Y)^2*(3*X^2+14*X*Y+27*Y^2) := by ring
    rw [←sub_nonneg,he]
    positivity
  exact_mod_cast H x y (by positivity) (by positivity)

theorem two_two (x y : ℕ) : 256*(x^2*y^2) ≤ 27*(x+y)^4 := by
  calc
    _ = 16*(4*(x*y))^2 := by ring
    _ ≤ 27*((x+y)^2)^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (pair x y) _)
    _ = _ := by ring

end Rudin.Distances
