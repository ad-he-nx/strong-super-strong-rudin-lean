module

public import Pivot.FirstDecision

@[expose] public section

/-!
Root for a combined replay. The first two implications have genuinely
different inputs. All following conjuncts are unconditional, including
the full earlier reduction. No arithmetic table is treated as an axiom.
-/
set_option autoImplicit false

namespace RudinPivot
open RudinsConjecture RudinWindow

theorem packets :
    (Base → Early 16000 → Extended → ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ∧
    (Base → Early 16000 → Default → PS3 → ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ∧
    (∀ (n : Fin 5 → ℕ) (q a : ℕ), 0 < q → 0 < a → 2 ∣ q → Nat.Coprime q a →
      StrictMono n → (∀ i, IsSquare (q * n i + a)) →
        0.011595 * Real.log (q : ℝ) ≤
          7.04638 * Real.log ((n 4 - n 0 : ℕ) : ℝ) + 1.088 +
            max 9 (Real.log (7 * ((n 4 - n 0 : ℕ) : ℝ)))) ∧
    M4 ∧ M5 ∧ PS5AfterM5 ∧
    (∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a → 8 ∣ q → Q N 24 1 < Q N q a →
      Q N q a ≤ 401 ∧ q < 2^6900) ∧
    (∀ N q a : ℕ, 60101 ≤ N → IsNontrivial q a → 8 ∣ q → Q N q a ≤ Q N 24 1) ∧
    (∀ N q a : ℕ, 6 ≤ N → (∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M) →
      IsNontrivial q a → Q N 24 1 < Q N q a →
      5 ≤ Q N q a ∧ Q N q a ≤ 401 ∧ 6 ≤ N ∧ N ≤ 60100 ∧ q ≠ 24 ∧
        1 ≤ q ∧ q < 2^6900 ∧ 1 ≤ a ∧ a < 2^13830 ∧ 4*a < (q*N)^2) ∧
    ((∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^6900) 60100 = true) ∧
    ((¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^6900) 60100 = false) ∧
    ((¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      ∃ N q a : ℕ, 6 ≤ N ∧ N ≤ 60100 ∧ IsNontrivial q a ∧ q ≠ 24 ∧
        q < 2^6900 ∧ a < 2^13830 ∧ 5 ≤ Q N q a ∧ Q N q a ≤ 401 ∧
        Q N 24 1 < Q N q a) ∧
    ((∀ (n : Fin 5 → ℕ) (q a : ℕ), 0 < q → 0 < a → Nat.Coprime q a →
      StrictMono n → (∀ i, IsSquare (q * n i + a)) →
        0.011595 * Real.log (q : ℝ) ≤
          7.725 * Real.log ((n 4 - n 0 : ℕ) : ℝ) + 8 +
            max 9 (Real.log (7 * ((n 4 - n 0 : ℕ) : ℝ)))) ∧
    (∀ (n : Fin 5 → ℕ) (q a : ℕ), 0 < q → 0 < a → Nat.Coprime q a →
      StrictMono n → (∀ i, IsSquare (q * n i + a)) → q < (n 4 - n 0) ^ 1725) ∧
    (∀ (n : Fin 5 → ℕ) (q a : ℕ), 0 < q → 0 < a → Nat.Coprime q a →
      StrictMono n → (∀ i, IsSquare (q * n i + a)) → n 4 - n 0 ≤ 50 → q < 2 ^ 6000) ∧
    (∀ N q a : ℕ, IsNontrivial q a → 5 ≤ Q N q a → q < N ^ 1725) ∧
    (∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a → 10 ^ 3135 < q → Q N q a ≤ Q N 24 1) ∧
    ((∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      ∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a → q ≤ 10 ^ 3135 → Q N q a ≤ Q N 24 1) ∧
    ((¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      ∃ N q a : ℕ, 6 ≤ N ∧ IsNontrivial q a ∧ q ≤ 10 ^ 3135 ∧ Q N 24 1 < Q N q a)) ∧
    (∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a → Q N 24 1 < Q N q a →
      5 ≤ Q N q a ∧ Q N q a ≤ 1999 ∧ 6 ≤ N ∧ N ≤ 1498500 ∧ q ≠ 24 ∧
      1 ≤ q ∧ q < 2^10100 ∧ 1 ≤ a ∧ a < 2^20240 ∧ 4*a < (q*N)^2) ∧
    (∀ N : ℕ, 1498501 ≤ N → Q N 24 1 = Qmax N) ∧
    ((∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔ FiniteBox) ∧
    ((¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      ∃ N q a : ℕ, 6 ≤ N ∧ N ≤ 1498500 ∧ IsNontrivial q a ∧ q ≠ 24 ∧
        q < 2^10100 ∧ a < 2^20240 ∧ 5 ≤ Q N q a ∧ Q N q a ≤ 1999 ∧
        Q N 24 1 < Q N q a) ∧
    ((∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^10100) 1498500 = true) ∧
    ((¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^10100) 1498500 = false) :=
  ⟨rudins_conjecture_strong_of_three, rudins_conjecture_strong_of_default_and_ps3,
    Block.even_five, RudinMiddle.short, RudinMiddle.large, RudinDet.ps5,
    fun _ _ _ => eight_bounds, fun _ _ _ => long_eight, fun _ _ _ => first_box,
    first_decision, first_negative, first_counterexample, reduced⟩

end RudinPivot
