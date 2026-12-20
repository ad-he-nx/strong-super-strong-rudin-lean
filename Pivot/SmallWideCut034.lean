module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch7 : scan bans 93 2 false [9, 0] 4951760157141521099596496895 = true := by decide +kernel

theorem branch220 : scan bans 101 4 false [13, 6, 2, 0] 1238545043455197679439577087 = true := by decide +kernel

theorem branch318 : scan bans 101 4 false [16, 4, 1, 0] 12125092220911411515294 = true := by decide +kernel

end RudinSmall.Dual
