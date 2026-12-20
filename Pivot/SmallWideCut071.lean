module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch343 : scan bans 102 3 false [2, 1, 0] 10037389959339430901710847 = true := by decide +kernel

theorem branch308 : scan bans 98 5 false [26, 22, 5, 1, 0] 395991760358936150015 = true := by decide +kernel

theorem branch179 : scan bans 95 3 false [14, 2, 0] 1254060860482912019575472127 = true := by decide +kernel

theorem branch35 : scan bans 96 4 false [18, 11, 7, 0] 38685939822317386652975103 = true := by decide +kernel

end RudinSmall.Dual
