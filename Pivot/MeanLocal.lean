module

public import Pivot.MeanAligned
public import Pivot.MeanResidue

@[expose] public section

set_option autoImplicit false
open RudinPivot
namespace RudinMean

theorem localBound {q L : ℕ} (D : Data q L) : LocalGoal D := by
  intro hb p d hd
  by_cases hp : p.val = 2
  · exact at_two hd hp hb
  exact odd_prime hd hp

end RudinMean
