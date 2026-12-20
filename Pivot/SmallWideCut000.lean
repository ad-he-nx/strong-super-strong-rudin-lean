module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch113 : scan bans 101 3 false [6, 4, 0] 97931836563539492385849343 = true := by decide +kernel

theorem branch108 : scan bans 100 3 false [8, 4, 0] 1393612075438336571363810813 = true := by decide +kernel

theorem branch0 : scan bans 100 1 false [0] 633825300114114700748351602687 = true := by decide +kernel

theorem branch137 : scan bans 97 4 false [15, 12, 3, 0] 52704983067741576045 = true := by decide +kernel

theorem branch336 : scan bans 104 4 false [15, 3, 1, 0] 66575864239428198269 = true := by decide +kernel

end RudinSmall.Dual
