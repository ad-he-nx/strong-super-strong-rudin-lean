module

public import Pivot.Decision

@[expose] public section

/-!
Joint root for the independent export.
The quantified equality and its negation occur on the left of equivalences.
The values of the finite test and the small-step comparison are not proved.
-/
set_option autoImplicit false

namespace RudinPivot
open RudinsConjecture

theorem reduced :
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
  ⟨checked, fun _ _ _ => strict_box, long_lengths, strong_iff_box, failure_iff_box,
    decision, negative⟩

end RudinPivot
