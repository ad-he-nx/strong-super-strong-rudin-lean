module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch94 : scan bans 98 3 false [12, 4, 0] 49532187003063299118198545917 = true := by decide +kernel

theorem branch219 : scan bans 99 5 false [28, 19, 6, 2, 0] 604856440490627719757823 = true := by decide +kernel

theorem branch214 : scan bans 99 5 false [19, 13, 7, 2, 0] 40255137385828548022 = true := by decide +kernel

end RudinSmall.Dual
