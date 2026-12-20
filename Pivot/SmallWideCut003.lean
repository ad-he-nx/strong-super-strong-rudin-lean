module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch169 : scan bans 106 3 false [4, 3, 0] 5070603298162549351219403423743 = true := by decide +kernel

theorem branch51 : scan bans 96 4 false [17, 13, 6, 0] 1276928763964923530132324351 = true := by decide +kernel

end RudinSmall.Dual
