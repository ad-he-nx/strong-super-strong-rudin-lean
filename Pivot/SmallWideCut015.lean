module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch135 : scan bans 96 3 false [12, 3, 0] 267589336236825989896133615 = true := by decide +kernel

theorem branch305 : scan bans 98 3 false [5, 1, 0] 10676090026147550416863231 = true := by decide +kernel

end RudinSmall.Dual
