module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch233 : scan bans 100 4 false [25, 3, 2, 0] 8264141345021879123967 = true := by decide +kernel

theorem branch32 : scan bans 97 3 false [13, 7, 0] 9543297018378124944880959487 = true := by decide +kernel

theorem branch151 : scan bans 99 4 false [14, 8, 3, 0] 307052348182963593150463 = true := by decide +kernel

end RudinSmall.Dual
