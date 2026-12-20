module

public import Pivot.PivotTransfer
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Lattice.Nat

/-! Integer square counts for the span argument. The declaration names
implement the interface used by the v2 development. The natural-number
side uses Smith's `RudinsConjecture.Q` directly. -/

@[expose] public section

namespace RudinABC

noncomputable def squareIndices (N : ℕ) (q a : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => IsSquare (q * (j : ℤ) + a))

noncomputable def QZ (N : ℕ) (q a : ℤ) := (squareIndices N q a).card

theorem mem_squareIndices (N n : ℕ) (q a : ℤ) :
    n ∈ squareIndices N q a ↔ n < N ∧ IsSquare (q * (n : ℤ) + a) :=
  Finset.mem_filter.trans (and_congr_left' Finset.mem_range)

theorem QZ_le_length (N : ℕ) (q a : ℤ) : QZ N q a ≤ N := by
  have sub : squareIndices N q a ⊆ Finset.range N :=
    fun j hj => Finset.mem_range.mpr ((mem_squareIndices N j q a).mp hj).1
  exact (Finset.card_le_card sub).trans_eq (Finset.card_range N)

theorem isSquare_intNatCast_iff (m : ℕ) : IsSquare (m : ℤ) ↔ IsSquare m :=
  Int.isSquare_natCast_iff

theorem Upstream.count_eq_integer (N q a : ℕ) :
    RudinsConjecture.Q N q a = QZ N q a := by
  unfold RudinsConjecture.Q QZ
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext j
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_squareIndices,
    ← Nat.cast_mul, ← Nat.cast_add, Int.isSquare_natCast_iff]

end RudinABC
