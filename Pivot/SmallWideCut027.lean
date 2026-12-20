module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch225 : scan bans 104 4 false [7, 5, 2, 0] 9690886318658870684155903 = true := by decide +kernel

theorem branch256 : scan bans 95 3 false [13, 1, 0] 272374883111524320518602751 = true := by decide +kernel

theorem branch148 : scan bans 100 4 false [11, 9, 3, 0] 194423464495649643503 = true := by decide +kernel

end RudinSmall.Dual
