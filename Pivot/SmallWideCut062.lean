module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch224 : scan bans 104 3 false [5, 2, 0] 40397796934487870094557839359 = true := by decide +kernel

theorem branch302 : scan bans 100 5 false [34, 11, 6, 1, 0] 1242551534436422246135 = true := by decide +kernel

theorem branch187 : scan bans 96 4 false [14, 13, 2, 0] 76581071982125062815743 = true := by decide +kernel

end RudinSmall.Dual
