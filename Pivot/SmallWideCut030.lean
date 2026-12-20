module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch200 : scan bans 100 3 false [9, 2, 0] 11030376126791879809730347007 = true := by decide +kernel

theorem branch92 : scan bans 96 3 false [14, 4, 0] 4096203696635851359807078399 = true := by decide +kernel

theorem branch36 : scan bans 97 4 false [14, 11, 7, 0] 911951832021965993983 = true := by decide +kernel

end RudinSmall.Dual
