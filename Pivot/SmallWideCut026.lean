module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch175 : scan bans 92 3 false [15, 2, 0] 265766521514558610747686911 = true := by decide +kernel

theorem branch313 : scan bans 102 5 false [26, 7, 5, 1, 0] 216729728458839556095 = true := by decide +kernel

theorem branch106 : scan bans 99 4 false [16, 9, 4, 0] 9506807765493109219295 = true := by decide +kernel

end RudinSmall.Dual
