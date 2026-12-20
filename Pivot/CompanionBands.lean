module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Binary parameters in the prime-companion proof, including the short initial band. -/
set_option autoImplicit false
namespace RudinCompanion

structure Band (K m h d : ℕ) : Prop where
  many : 2000 ≤ K
  low : 11 ≤ m
  bottom : 2^m ≤ K ∨ m = 11
  top : K < 2^(m+1)
  split : m = h+d
  side : 4 ≤ d
  left : 2*d ≤ h+1
  right : h ≤ 2*d+1

theorem bands {K : ℕ} (many : 2000 ≤ K) : ∃ m h d, Band K m h d := by
  let m := max 11 (Nat.log 2 K)
  let d := (m+1)/3
  have low : 11 ≤ m := le_max_left _ _
  have power : Nat.log 2 K ≤ m := le_max_right _ _
  have bottom : 2^m ≤ K ∨ m = 11 := by
    rcases le_total 11 (Nat.log 2 K) with ge|le
    · left
      rw [show m = Nat.log 2 K from max_eq_right ge]
      exact Nat.pow_log_le_self 2 (by omega)
    · exact Or.inr (max_eq_left le)
  have top : K < 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right power 1))
  refine ⟨m,m-d,d,many,low,bottom,top,?_,?_,?_,?_⟩ <;> unfold d <;> omega

theorem quadratic_growth {m : ℕ} (low : 11 ≤ m) :
    2*(4*(m+3)^2+152)+1 < 2^m := by
  induction m,low using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2:ℕ) m]
    nlinarith only [ih,hm,Nat.zero_le (m^2)]

theorem square_dominated {d : ℕ} (side : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d,side using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ (2:ℕ) d]
    nlinarith only [ih,hd,Nat.mul_le_mul_right d hd]

namespace Band
variable {K m h d : ℕ} (b : Band K m h d)

include b
theorem seven : 7 ≤ h := by
  have := b.side
  have := b.left
  omega

theorem below {s : ℕ} (lt : s < m) : 2^s < K := by
  rcases b.bottom with lo|e
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) lt) lo
  · have many := b.many
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show s ≤ 10 by omega)) (by omega)

theorem room : 2^h*(2^d-1) < K := by
  rcases b.bottom with lo|e
  · rw [b.split,pow_add] at lo
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.sub_lt (by positivity) (by decide)) (by positivity)) lo
  · have low := b.side
    have left := b.left
    have split := b.split
    have many := b.many
    rw [show d=4 by omega,show h=7 by omega]
    omega

theorem small : 2*(4*(m+3)^2+152)+1 < K := by
  rcases b.bottom with lo|e
  · exact (quadratic_growth b.low).trans_le lo
  · have := b.many
    rw [e]
    omega

theorem support : 2*(m+3)^2+272 ≤ 6*h*d^2 := by
  rw [b.split]
  have four := b.side
  have seven := b.seven
  have hmax := b.right
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le four
  obtain ⟨v,ev⟩ := Nat.exists_eq_add_of_le seven
  have c : 2*h+4*d+26 ≤ 6*d^2 := by
    nlinarith only [hmax,four,Nat.mul_le_mul_right d four]
  rw [ev,eu] at c ⊢
  nlinarith only [Nat.mul_le_mul_left v c,Nat.zero_le u,Nat.zero_le (u^2)]

end Band
end RudinCompanion
