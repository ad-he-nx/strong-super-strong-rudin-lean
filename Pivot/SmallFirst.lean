module

public import Pivot.MeanThreshold
public import Pivot.SmallTwentyFour

@[expose] public section

/-! The first remaining failure after the short arithmetic checks. -/
set_option autoImplicit false
namespace RudinSmall
open RudinsConjecture RudinWindow RudinPivotTransfer

theorem next_row (small : Base) {N q a : ℕ} (hN : 6 ≤ N)
    (earlier : ∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M)
    (good : IsNontrivial q a) (strict : Q N 24 1 < Q N q a) :
    Nonempty (Row (Q N q a) N q a) ∧ 53 ≤ N ∧ N ≤ 17876 ∧
    13 ≤ Q N q a ∧ Q N q a ≤ 219 ∧ q ≠ 24 ∧ 24 ∣ q ∧ q < 2^3200 := by
  obtain ⟨five,few,_,bound,ne,_,power,_⟩ := mean_box hN earlier good strict
  have many : 13 ≤ Q N q a := by
    by_contra! low
    have tiny : Q N q a ≤ 12 := by omega
    have len := length strict
    exact strict.not_ge (small N q a hN (len.trans (twelve tiny)) good ne power five tiny len)
  obtain ⟨n,mono,marks⟩ := positions (q:=q) (a:=a) (N:=N) rfl
  let r : Row (Q N q a) N q a :=
    ⟨hN,earlier,good,rfl,strict,many,n,mono,fun i => (marks i).1,fun i => (marks i).2⟩
  exact ⟨⟨r⟩,r.above_base,bound,many,few,ne,r.twentyfour,(eight_mean hN good r.eight strict many).2⟩


theorem low_of_base (small : Base) (N : ℕ) (hN : 6 ≤ N) (hi : N ≤ 52) :
    Q N 24 1 = Qmax N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    apply (score_iff N).mpr
    intro q a good
    apply le_of_not_gt
    intro strict
    have earlier : ∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M :=
      fun M l six => ih M l six (l.le.trans hi)
    have lo := (next_row small hN earlier good strict).2.1
    omega

end RudinSmall
