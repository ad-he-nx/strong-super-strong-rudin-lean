module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch162 : scan bans 98 4 false [22, 5, 3, 0] 39402245341443602251775 = true := by decide +kernel

theorem branch232 : scan bans 101 3 false [3, 2, 0] 12145926593940727489626111 = true := by decide +kernel

theorem branch279 : scan bans 99 4 false [20, 8, 1, 0] 1511707613651532095806973 = true := by decide +kernel

end RudinSmall.Dual
