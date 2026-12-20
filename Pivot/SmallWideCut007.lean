module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch222 : scan bans 102 4 false [7, 6, 2, 0] 3022855809046662889865215 = true := by decide +kernel

theorem branch198 : scan bans 98 4 false [13, 10, 2, 0] 1238252007691525735890026495 = true := by decide +kernel

theorem branch97 : scan bans 95 4 false [18, 11, 4, 0] 801628731230952341375 = true := by decide +kernel

end RudinSmall.Dual
