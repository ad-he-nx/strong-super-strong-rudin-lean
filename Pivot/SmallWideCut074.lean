module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch333 : scan bans 101 4 false [20, 3, 1, 0] 302526602808836646502399 = true := by decide +kernel

theorem branch98 : scan bans 96 4 false [17, 11, 4, 0] 319157523182906524695527423 = true := by decide +kernel

theorem branch253 : scan bans 93 4 false [19, 14, 1, 0] 1823423758198041758138367 = true := by decide +kernel

theorem branch136 : scan bans 96 4 false [17, 12, 3, 0] 184965779234870549502417903 = true := by decide +kernel

end RudinSmall.Dual
