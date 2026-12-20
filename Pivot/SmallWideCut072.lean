module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch315 : scan bans 99 3 false [4, 1, 0] 24234594494276660531036159 = true := by decide +kernel

theorem branch180 : scan bans 95 4 false [16, 14, 2, 0] 76246544563870294343679 = true := by decide +kernel

theorem branch262 : scan bans 96 4 false [14, 12, 1, 0] 19811879095791266818772959231 = true := by decide +kernel

theorem branch326 : scan bans 102 5 false [25, 11, 4, 1, 0] 62879499003646427062 = true := by decide +kernel

end RudinSmall.Dual
