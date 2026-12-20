module

public import Pivot.FirstFailure

@[expose] public section

/-!
Decision and negation for the smaller first-failure box.
The Boolean is specified, not evaluated.
-/
set_option autoImplicit false
namespace RudinPivot
open RudinsConjecture RudinPivotTransfer

theorem first_decision :
    (∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^6900) 60100 = true := by
  rw [test_eq]
  constructor
  · intro ok q _ s _ g _ _ _ _ _ good
    exact (score_iff _).mp (ok _ (length_ge s)) q _ good
  · intro cover N hN
    induction N using Nat.strong_induction_on with
    | h N ih =>
      apply (score_iff N).mpr
      intro q a good
      apply le_of_not_gt
      intro strict
      obtain ⟨_,_,_,len,ne,_,step,_⟩ := first_box hN ih good strict
      obtain ⟨s,g,pos,lt,pg,dvd,le,h,better⟩ := endpoint_witness hN good strict
      exact better.not_ge (cover q step s (lt.trans_le len) g le pos pg dvd ne h)

theorem first_negative :
    (¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^6900) 60100 = false := by
  rw [first_decision, Bool.not_eq_true]

theorem first_counterexample :
    (¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
    ∃ N q a : ℕ, 6 ≤ N ∧ N ≤ 60100 ∧ IsNontrivial q a ∧ q ≠ 24 ∧
      q < 2^6900 ∧ a < 2^13830 ∧ 5 ≤ Q N q a ∧ Q N q a ≤ 401 ∧ Q N 24 1 < Q N q a := by
  constructor
  · contrapose!
    intro none N hN
    induction N using Nat.strong_induction_on with
    | h N ih =>
      apply (score_iff N).mpr
      intro q a good
      apply le_of_not_gt
      intro strict
      obtain ⟨lo,hi,_,len,ne,_,step,_,start,_⟩ := first_box hN ih good strict
      exact strict.not_ge (none N q a hN len good ne step start lo hi)
  · rintro ⟨N,q,a,hN,_,good,_,_,_,_,_,strict⟩ full
    exact strict.not_ge ((score_iff _).mp (full N hN) q a good)

end RudinPivot
