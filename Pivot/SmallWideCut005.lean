module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch70 : scan bans 95 3 false [11, 5, 0] 167797487052565668555653119 = true := by decide +kernel

theorem branch42 : scan bans 102 3 false [8, 7, 0] 67469896165493999996921446399 = true := by decide +kernel

theorem branch134 : scan bans 96 4 false [15, 13, 3, 0] 2412752177956676165501 = true := by decide +kernel

end RudinSmall.Dual
