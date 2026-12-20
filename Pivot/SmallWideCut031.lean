module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch16 : scan bans 93 2 false [8, 0] 4951760157141521099596496895 = true := by decide +kernel

theorem branch259 : scan bans 94 3 false [12, 1, 0] 18042981739424196950228991 = true := by decide +kernel

theorem branch10 : scan bans 95 3 false [15, 9, 0] 226375915739791258539253743 = true := by decide +kernel

end RudinSmall.Dual
