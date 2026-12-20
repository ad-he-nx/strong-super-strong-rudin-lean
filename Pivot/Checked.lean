module

public import Pivot.Application
public import Pivot.Base

@[expose] public section

/-!
Root for transitive replay. The last two clauses display the exact target
and its negation, each reduced to a statement with a bound on the step.
The last clause is an equivalence and supplies no witness.
-/

set_option autoImplicit false

open RudinsConjecture
open RudinPivotTransfer
namespace RudinPivot

private lemma extend {q L N k : ℕ} (h : q < L ^ k) (le : L ≤ N) :
    q < N ^ k := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left le k)

/-- Any five hits in the first N terms imply a bound with fixed exponent. -/
theorem step_bound (N q a : ℕ) (ha : IsNontrivial q a) (h : 5 ≤ Q N q a) :
    q < N ^ 1725 := by
  obtain ⟨n,mono,hit⟩ := positions (N:=N) (q:=q) (a:=a) rfl
  let f : Fin 5 → Fin (Q N q a) := Fin.castLE h
  have mf : StrictMono f := fun _ _ lt => lt
  have e := five_power (n ∘ f) q a ha.1 ha.2.1 ha.2.2.1 (mono.comp mf)
    (fun i => (hit (f i)).2)
  have lt : (n ∘ f) 4 - (n ∘ f) 0 ≤ N := (Nat.sub_le _ _).trans (hit (f 4)).1.le
  exact extend e lt

theorem checked :
    (∀ (n : Fin 5 → ℕ) (q a : ℕ), 0 < q → 0 < a → Nat.Coprime q a →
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
      ∃ N q a : ℕ, 6 ≤ N ∧ IsNontrivial q a ∧ q ≤ 10 ^ 3135 ∧ Q N 24 1 < Q N q a) :=
  ⟨five, five_power, base_power, step_bound, large_step_comparison, small_step_iff, failure_iff_small⟩

end RudinPivot
