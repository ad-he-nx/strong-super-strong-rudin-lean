module

public import Pivot.Endpoint

@[expose] public section

/-!
A finite arithmetic specification of the unresolved part.
There is no evaluation of the full test here.
-/
set_option autoImplicit false

namespace RudinPivot
open RudinsConjecture RudinPivotTransfer

-- Reused from the earlier standalone descent/even/Explicit.lean.
def score (N q a : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => Nat.sqrt (q*i+a) ^ 2 = q*i+a)).card

theorem score_eq (N q a : ℕ) : score N q a = Q N q a := by
  unfold score Q
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq,
    ← Nat.exists_mul_self', isSquare_iff_exists_sq]
  exact and_congr_right (fun _ => exists_congr fun _ => eq_comm)

/-- Both bounds are exclusive. Check only candidate starts from a root gap. -/
def test (stepBound spanBound : ℕ) : Bool :=
  (List.range stepBound).all fun q =>
    (List.range spanBound).all fun s =>
      (List.range ((q*s).sqrt+1)).all fun g =>
        let a := startFor q s g
        decide (0 < s → 0 < g → g ∣ q*s → q ≠ 24 →
          (1 ≤ q ∧ 1 ≤ a ∧ q.Coprime a ∧ (q,a) ≠ (1,1)) →
            score (lengthFor s) q a ≤ score (lengthFor s) 24 1)

theorem test_eq (B D : ℕ) :
    test B D = true ↔ ∀ q < B, ∀ s < D, ∀ g ≤ (q*s).sqrt,
      0 < s → 0 < g → g ∣ q*s → q ≠ 24 → IsNontrivial q (startFor q s g) →
        Q (lengthFor s) q (startFor q s g) ≤ Q (lengthFor s) 24 1 := by
  simp only [test, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_eq, score_eq, IsNontrivial]

theorem decision :
    (∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^10100) 1498500 = true := by
  rw [test_eq]
  constructor
  · intro ok q _ s _ g _ _ _ _ _ good
    exact (score_iff _).mp (ok _ (length_ge s)) q _ good
  · intro cover N hN
    apply (score_iff N).mpr
    intro q a good
    apply le_of_not_gt
    intro strict
    obtain ⟨_,_,_,len,ne,_,step,_⟩ := strict_box hN good strict
    obtain ⟨s,g,pos,lt,pg,dvd,le,h,better⟩ := endpoint_witness hN good strict
    exact better.not_ge (cover q step s (lt.trans_le len) g le pos pg dvd ne h)

theorem negative :
    (¬ ∀ (N : ℕ) (_ : 6 ≤ N), Q N 24 1 = Qmax N) ↔
      test (2^10100) 1498500 = false := by
  rw [decision, Bool.not_eq_true]

end RudinPivot
