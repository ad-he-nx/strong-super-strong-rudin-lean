module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch211 : scan bans 98 4 false [19, 7, 2, 0] 3627367754654246229770239 = true := by decide +kernel

theorem branch122 : scan bans 90 3 false [17, 3, 0] 112826780008721563445624831 = true := by decide +kernel

theorem branch238 : scan bans 103 4 false [19, 3, 2, 0] 2951479051793528258559 = true := by decide +kernel

end RudinSmall.Dual
