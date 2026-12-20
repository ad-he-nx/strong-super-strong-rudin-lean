/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SharpDistances
public import Rudin.Height

@[expose] public section


/-! The three possible choices of center. U is the product of the four
distances incident with it, V the product of the remaining six. -/
namespace Rudin.Distances

structure Shape where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d

namespace Shape
variable (s : Shape)

def span := s.a+s.b+s.c+s.d

def U : Fin 3 → ℕ :=
  ![s.a*s.b*(s.b+s.c)*(s.b+s.c+s.d),
    (s.a+s.b)*s.b*s.c*(s.c+s.d),
    (s.a+s.b+s.c)*(s.b+s.c)*s.c*s.d]

def V : Fin 3 → ℕ :=
  ![(s.a+s.b)*(s.a+s.b+s.c)*s.span*s.c*(s.c+s.d)*s.d,
    s.a*(s.a+s.b+s.c)*s.span*(s.b+s.c)*(s.b+s.c+s.d)*s.d,
    s.a*(s.a+s.b)*s.span*s.b*(s.b+s.c+s.d)*(s.c+s.d)]

theorem pos : 0 < s.span := by unfold span; have := s.ha; omega

theorem product (i : Fin 3) : s.U i * s.V i = ten s.a s.b s.c s.d := by
  fin_cases i <;> simp [U,V,ten,span] <;> ac_rfl

theorem pos_UV (i : Fin 3) : 0 < s.U i ∧ 0 < s.V i := by
  have ha := s.ha
  have hb := s.hb
  have hc := s.hc
  have hd := s.hd
  have hh : 0 < s.U i * s.V i := by rw [product]; unfold ten; positivity
  constructor <;> apply Nat.pos_of_ne_zero <;> intro he <;> simp [he] at hh

theorem split (i : Fin 3) : 256*s.U i ≤ 27*s.span^4 := by
  fin_cases i
  · have hh : s.b*(s.b+s.c)*(s.b+s.c+s.d) ≤ (s.b+s.c+s.d)^3 := by
      rw [pow_succ,sq]; gcongr 2 <;> omega
    simpa [U,span,mul_assoc,add_assoc] using
      (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left s.a hh)).trans (one_three s.a (s.b+s.c+s.d))
  · have hh : (s.a+s.b)*s.b*s.c*(s.c+s.d) ≤ (s.a+s.b)^2*(s.c+s.d)^2 := by
      rw [sq,sq,mul_assoc ((s.a+s.b)*s.b)]
      gcongr 2 <;> omega
    simpa [U,span,add_assoc] using
      (Nat.mul_le_mul_left 256 hh).trans (two_two (s.a+s.b) (s.c+s.d))
  · have hh : (s.a+s.b+s.c)*(s.b+s.c)*s.c ≤ (s.a+s.b+s.c)^3 := by
      rw [pow_succ,sq]; gcongr 2 <;> omega
    have he := (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left s.d hh)).trans
      (one_three s.d (s.a+s.b+s.c))
    rw [add_comm s.d,mul_comm s.d] at he
    simpa [span,U] using he

end Shape
end Rudin.Distances
