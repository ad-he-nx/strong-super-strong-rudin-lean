module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch128 : scan bans 93 3 false [14, 3, 0] 3185422726171649047623892991 = true := by decide +kernel

theorem branch101 : scan bans 98 3 false [10, 4, 0] 390583230295760844716244991 = true := by decide +kernel

theorem branch19 : scan bans 95 3 false [15, 8, 0] 11267884007272946463519277055 = true := by decide +kernel

end RudinSmall.Dual
