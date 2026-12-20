module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch212 : scan bans 99 4 false [17, 7, 2, 0] 3043708011712134216806399 = true := by decide +kernel

theorem branch301 : scan bans 100 4 false [11, 6, 1, 0] 20355684838691835993847 = true := by decide +kernel

theorem branch30 : scan bans 95 3 false [15, 7, 0] 15948586231255853514906140671 = true := by decide +kernel

end RudinSmall.Dual
