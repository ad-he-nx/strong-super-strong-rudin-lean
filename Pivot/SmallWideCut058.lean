module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch281 : scan bans 101 4 false [9, 8, 1, 0] 590295810358705651711 = true := by decide +kernel

theorem branch282 : scan bans 96 3 false [7, 1, 0] 6555825269843784967913471 = true := by decide +kernel

theorem branch263 : scan bans 97 4 false [13, 12, 1, 0] 302821750714015999328255 = true := by decide +kernel

end RudinSmall.Dual
