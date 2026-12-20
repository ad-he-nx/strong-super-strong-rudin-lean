module

public import Pivot.CompleteReduction
public import Pivot.WindowJoin

@[expose] public section

/-!
A conditional route for the exact strong Rudin statement. The two general
height inputs of the independent transfer, DataEstimate and BasePower, are
discharged here. The seven remaining premises are part of the theorem type.
-/
set_option autoImplicit false

namespace RudinsConjecture
open RudinWindow

theorem rudins_conjecture_strong_of_windows
    (base : Base) (early : Early 3200) (profile : Default)
    (support : M4) (size : M5) (upper : PS3) (lower : PS5AfterM5)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_data_middle (fun d => RudinPivot.estimate d)
    RudinPivot.base_power base early profile support size upper lower N hN

end RudinsConjecture
