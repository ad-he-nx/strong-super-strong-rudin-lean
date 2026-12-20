module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch126 : scan bans 94 3 false [16, 3, 0] 4375581861383354252250841087 = true := by decide +kernel

theorem branch338 : scan bans 101 5 false [34, 14, 3, 1, 0] 285886102977724284927 = true := by decide +kernel

theorem branch150 : scan bans 98 4 false [22, 8, 3, 0] 1251676110011640548687871 = true := by decide +kernel

end RudinSmall.Dual
