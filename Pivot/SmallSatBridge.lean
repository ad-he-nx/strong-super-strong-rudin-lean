module

public import Pivot.SmallOddTorsion
public import Pivot.SmallSaturation
public import Pivot.SmallPoint

@[expose] public section

/-! Optional adapter to the quartet sieve. -/

set_option autoImplicit false
noncomputable section
namespace RudinEC.Quad

variable (F : Quad)

/-- Both group hypotheses from one finite test on the shape. -/
theorem odd_conditions (rounds : ℕ)
    (check : SmallSat.pairCheck F.b F.c F.d rounds = true) :
    RudinDescent.noOddTorsion (E F.u F.v).Point ∧ RudinDescent.saturated F.T := by
  change (SmallSat.satCheck F.b F.c F.d F.u F.v &&
    SmallSat.freeCheck F.u F.v rounds) = true at check
  rw [Bool.and_eq_true] at check
  exact ⟨noOddTorsion_of_check F.upos F.ult rounds check.2,
    F.saturated_of_check check.1⟩

/-- The separate representatives criterion and numerical floor test
still have to be provided. The sieve uses a natural multiplier. -/
theorem sieve_of_checks (reps : RudinDescent.representatives ht F.T)
    (rounds : ℕ) (check : SmallSat.pairCheck F.b F.c F.d rounds = true)
    (L j : ℕ) (large : 200 < 3*L) (cert : floorTest F.u F.v F.B L j) :
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ≤ cutoff L j ∧ F.admissible m := by
  obtain ⟨free, sat⟩ := F.odd_conditions rounds check
  exact F.sieve reps free sat L j large cert

end RudinEC.Quad
