module

public import Pivot.Select
public import Pivot.PivotTransfer

@[expose] public section

set_option autoImplicit false

namespace RudinPivot

/-- Interface expected of the remaining height argument. -/
def DataEstimate : Prop :=
  ∀ {q L : ℕ}, Data q L →
    0.011595 * Real.log (q : ℝ) ≤
      7.725 * Real.log (L : ℝ) + 8 + max 9 (Real.log (7 * (L : ℝ)))

theorem pivot_of_estimate (h : DataEstimate) : RudinPivotTransfer.Pivot := by
  intro n q a good mono hits
  obtain ⟨d⟩ := select n q a good.1 good.2.1 good.2.2.1 mono hits
  exact h d

end RudinPivot
