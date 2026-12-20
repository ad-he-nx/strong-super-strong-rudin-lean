module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch321 : scan bans 100 5 false [27, 14, 4, 1, 0] 2570330221040059154415 = true := by decide +kernel

theorem branch349 : scan bans 103 5 false [26, 15, 2, 1, 0] 146807733582481588223 = true := by decide +kernel

theorem branch123 : scan bans 90 4 false [22, 17, 3, 0] 1220584161869213611327487 = true := by decide +kernel

end RudinSmall.Dual
