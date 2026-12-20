module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch102 : scan bans 98 4 false [17, 10, 4, 0] 313112734357308020147355647 = true := by decide +kernel

theorem branch316 : scan bans 99 4 false [23, 4, 1, 0] 7673845534663173472255 = true := by decide +kernel

theorem branch166 : scan bans 102 4 false [16, 5, 3, 0] 2213609288845146193919 = true := by decide +kernel

end RudinSmall.Dual
