module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch1 : scan bans 95 2 false [10, 0] 19807040628566084398385987583 = true := by decide +kernel

theorem branch270 : scan bans 98 3 false [10, 1, 0] 5115582001911320885587869695 = true := by decide +kernel

end RudinSmall.Dual
