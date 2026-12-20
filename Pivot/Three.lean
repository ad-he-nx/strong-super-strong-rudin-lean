module

public import Pivot.BlockJoin
public import Pivot.DetFinal
public import Pivot.MiddleLarge
public import Pivot.MiddleShort

@[expose] public section

/-!
The two routes have different finite domains. The shorter profile also
needs the averaged estimate PS3. All unproved inputs are explicit.
-/
set_option autoImplicit false
noncomputable section
namespace RudinsConjecture
open RudinWindow

theorem rudins_conjecture_strong_of_three
    (base : Base) (early : Early 16000) (profile : Extended)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_blocks base early profile
    RudinMiddle.short RudinMiddle.large RudinDet.ps5 N hN

theorem rudins_conjecture_strong_of_default_and_ps3
    (base : Base) (early : Early 16000) (profile : Default) (upper : PS3)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_windows base (early.restrict (by decide)) profile
    RudinMiddle.short RudinMiddle.large upper RudinDet.ps5 N hN

end RudinsConjecture
