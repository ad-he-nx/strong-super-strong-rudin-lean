module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch60 : scan bans 102 4 false [13, 7, 6, 0] 1237948026725564191134973951 = true := by decide +kernel

theorem branch81 : scan bans 99 3 false [7, 5, 0] 52646122142651522253586431 = true := by decide +kernel

end RudinSmall.Dual
