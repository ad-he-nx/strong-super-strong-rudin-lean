module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch230 : scan bans 104 4 false [11, 4, 2, 0] 38686066019327268567908351 = true := by decide +kernel

theorem branch197 : scan bans 98 3 false [10, 2, 0] 46114207982268308260560830463 = true := by decide +kernel

theorem branch204 : scan bans 98 4 false [18, 8, 2, 0] 5116473483998703648767 = true := by decide +kernel

end RudinSmall.Dual
