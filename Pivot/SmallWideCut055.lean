module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch141 : scan bans 98 3 false [10, 3, 0] 20696904479132108863874007039 = true := by decide +kernel

theorem branch243 : scan bans 91 3 false [19, 1, 0] 1046337102792668724821229567 = true := by decide +kernel

theorem branch163 : scan bans 98 5 false [29, 22, 5, 3, 0] 55244454845229301759 = true := by decide +kernel

end RudinSmall.Dual
