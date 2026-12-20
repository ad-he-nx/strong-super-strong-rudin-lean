/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Offsets

@[expose] public section


/-! The two negative and two positive offsets cannot give equal
products of squared magnitudes when the modulus exceeds the square
of the span. Only congruences and the ordering of the five values enter. -/
namespace Rudin.Distances
variable {s : Shape} {q A : ℕ}

theorem Shape.same_residue (s : Shape) (i : Fin 3) (q A : ℕ) (j : Fin 4) :
    s.sample i q A j ≡ A [MOD q] := by
  unfold Shape.sample Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

theorem Shape.less (s : Shape) (i : Fin 3) {q : ℕ} (hq : 0 < q) (A : ℕ)
    {j k : Fin 4} (h : j < k) : s.sample i q A j < s.sample i q A k :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (s.ordered i h) hq) _

theorem obstruction (h : Valid s q A) (hq : s.span^2 < q) :
    s.sample 1 q A 0 * s.sample 1 q A 1 * (s.dist 1 2*s.dist 1 3) ≠
    s.sample 1 q A 2 * s.sample 1 q A 3 * (s.dist 1 0*s.dist 1 1) := by
  intro he
  have ha := s.same_residue 1 q A
  have he₁ := ((ha 0).mul (ha 1)).mul_right (s.dist 1 2*s.dist 1 3)
  have he₂ := ((ha 2).mul (ha 3)).mul_right (s.dist 1 0*s.dist 1 1)
  rw [he] at he₁
  have hc : Nat.gcd q (A*A) = 1 := h.primitive.symm.mul_right h.primitive.symm
  have hh := Nat.ModEq.cancel_left_of_coprime hc (he₁.symm.trans he₂)
  have bd (j k : Fin 4) : s.dist 1 j*s.dist 1 k < q :=
    lt_of_le_of_lt (Nat.mul_le_mul (s.dist_le 1 j) (s.dist_le 1 k)) (by rwa [←sq])
  have hd := hh.eq_of_lt_of_lt (bd 2 3) (bd 0 1)
  rw [hd] at he
  have hl := Nat.mul_lt_mul_of_pos_right (s.less 1 h.step A (by decide : (0:Fin 4) < 2))
    (show 0 < s.sample 1 q A 1 from Nat.add_pos_left h.positive _)
  have hu := Nat.mul_lt_mul_of_pos_left (s.less 1 h.step A (by decide : (1:Fin 4) < 3))
    (show 0 < s.sample 1 q A 2 from Nat.add_pos_left h.positive _)
  exact (Nat.mul_lt_mul_of_pos_right (hl.trans hu)
    (Nat.mul_pos (s.dist_pos 1 0) (s.dist_pos 1 1))).ne he

end Rudin.Distances
