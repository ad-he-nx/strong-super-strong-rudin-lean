module

public import Pivot.Checked
public import Pivot.CompanionBox

@[expose] public section

/-!
The estimate used here is proved in Pivot.Estimate. No externally supplied
inequality or comparison is a premise of strict_box or long_lengths.
-/
set_option autoImplicit false

namespace RudinsConjecture
open RudinPivotTransfer

theorem strict_box {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (strict : Q N 24 1 < Q N q a) :
    5 ≤ Q N q a ∧ Q N q a ≤ 1999 ∧ 6 ≤ N ∧ N ≤ 1498500 ∧ q ≠ 24 ∧
    1 ≤ q ∧ q < 2^10100 ∧ 1 ≤ a ∧ a < 2^20240 ∧ 4*a < (q*N)^2 :=
  strict_box_of_data (fun d => RudinPivot.estimate d) hN good strict

theorem long_lengths (N : ℕ) (hN : 1498501 ≤ N) : Q N 24 1 = Qmax N := by
  apply (score_iff N).mpr
  intro q a good
  exact le_of_not_gt fun strict =>
    (Nat.not_le_of_gt hN) (strict_box (by omega) good strict).2.2.2.1

theorem strong_iff_box :
    (∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔ FiniteBox :=
  rudins_conjecture_strong_iff_box (fun d => RudinPivot.estimate d)

theorem failure_iff_box :
    (¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      ∃ N q a : ℕ, 6 ≤ N ∧ N ≤ 1498500 ∧ IsNontrivial q a ∧ q ≠ 24 ∧
        q < 2^10100 ∧ a < 2^20240 ∧ 5 ≤ Q N q a ∧ Q N q a ≤ 1999 ∧
        Q N 24 1 < Q N q a := by
  rw [strong_iff_box, FiniteBox]
  push Not
  rfl

end RudinsConjecture
