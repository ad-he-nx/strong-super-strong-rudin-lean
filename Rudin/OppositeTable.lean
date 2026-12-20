/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Factors

@[expose] public section


/-! The kernel checks a small sieve in the scaled root interval. If
two roots sum to a multiple of the period, S is their sum relative to
the first root. R is the length of the scaled root interval. -/
namespace Rudin.Opposite

def fit (S Q u : ℕ) := u^2%Q == (S*u)%Q

def accept (n R S Q : ℕ) : Bool :=
  if 27 ≤ Q ∧ Q ≠ 54 ∧ R^2 + R*(Q-S%Q) ≤ Q*pos n then
    decide ((List.range (R+1)).countP (fit S Q) ≤ n)
  else true

def residueCheck (n R S : ℕ) : Bool :=
  if S = R then
    (List.range (R^2+1)).all (accept n R S)
  else
    let D := R * (R-S + (S-R))
    (List.range (D/27+1)).all fun k =>
      if 0 < k ∧ k ∣ D then accept n R S (D/k) else true

def row (n R : ℕ) := (List.range (2*R+1)).all (residueCheck n R)

def passed (n : ℕ) := (List.range (2*pos n + 1)).all (row n)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem test4 : passed 4 = true := by decide +kernel
theorem test5 : passed 5 = true := by decide +kernel
theorem test6 : passed 6 = true := by decide +kernel
theorem test7 : passed 7 = true := by decide +kernel

end Rudin.Opposite
