module

public import Pivot.PrimeTransfer
public import Pivot.Joined

@[expose] public section

set_option autoImplicit false

namespace RudinsConjecture

/-- Conditional statement after discharging the large-hit branch directly. -/
theorem rudins_conjecture_strong_of_data_small
    (height : RudinPivot.DataEstimate)
    (small : RudinPivotTransfer.SmallStep)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_pivot_small
    (RudinPivot.pivot_of_estimate height) small N hN

end RudinsConjecture
