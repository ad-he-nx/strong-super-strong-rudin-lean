module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch330 : scan bans 99 4 false [26, 3, 1, 0] 1549231354286422982918143 = true := by decide +kernel

theorem branch247 : scan bans 93 3 false [16, 1, 0] 1346000770921265648912826367 = true := by decide +kernel

end RudinSmall.Dual
