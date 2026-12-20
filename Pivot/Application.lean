module

public import Pivot.Five
public import Pivot.PrimeJoin

@[expose] public section

/-!
All lengths for large steps and the precise reduction for the remaining steps.
SmallStep is a Prop supplied explicitly to the last implication. It is not
a declared axiom. The open premise is the positive primitive specialization
of Alexey Kravatskiy's computer-assisted theorem in weighted-signs.tex.
-/

set_option autoImplicit false

namespace RudinsConjecture

open RudinPivotTransfer RudinShort

/-- No lower bound on the length beyond that of the target. -/
theorem large_step_comparison (N q a : ℕ) (hN : 6 ≤ N)
    (good : IsNontrivial q a) (big : 10 ^ 3135 < q) : Q N q a ≤ Q N 24 1 := by
  by_contra bad
  have strict : Q N 24 1 < Q N q a := lt_of_not_ge bad
  obtain ⟨n,mono,hit,_,short⟩ := short_five (q := q) (a := a) hN rfl strict
  have hL : 0 < n 4 - n 0 := Nat.sub_pos_of_lt (mono (show (0:Fin 5) < 4 by decide))
  have p := RudinPivot.five n q a good.1 good.2.1 good.2.2.1 mono hit
  by_cases many : 2000 ≤ Q N q a
  · obtain ⟨r⟩ := make_row good (N := N) rfl strict many
    have length : n 4 - n 0 ≤ 2 * Q N q a := by
      clear big
      omega
    exact impossible r (by linarith only [large_step big]) hL length p
  · exact small_impossible big (lt_of_not_ge many) hL short p

/-- Literal target after supplying the external finite-step inequality. -/
theorem rudins_conjecture_strong_of_small (small : SmallStep)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_data_small (fun d => RudinPivot.estimate d) small N hN

theorem small_step_iff :
    (∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔ SmallStep := by
  exact ⟨fun h N q a hN good _ => (score_iff N).mp (h N hN) q a good,
    rudins_conjecture_strong_of_small⟩

/-- Exact negation in terms of a bounded-step witness. -/
theorem failure_iff_small :
    (¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      ∃ N q a : ℕ, 6 ≤ N ∧ IsNontrivial q a ∧ q ≤ 10 ^ 3135 ∧ Q N 24 1 < Q N q a := by
  rw [small_step_iff, SmallStep]
  push Not
  rfl

end RudinsConjecture
