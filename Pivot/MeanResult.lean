module

public import Pivot.MeanBridge
public import Pivot.MeanLocal
public import Pivot.MeanPS3
public import Pivot.Three

@[expose] public section

/-!
The sixth-root version of the averaged five-hit estimate. The implication
below has precisely the three finite arithmetic exclusions as hypotheses.
-/
set_option autoImplicit false
noncomputable section

namespace RudinMean

theorem averaged : RudinWindow.PS3 :=
  ps3 (fun D => bridge D) (fun D => localBound D)

end RudinMean

namespace RudinsConjecture
open RudinWindow

theorem rudins_conjecture_strong_of_finite
    (base : Base) (early : Early 16000) (profile : Default)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_default_and_ps3 base early profile RudinMean.averaged N hN

end RudinsConjecture
