module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch283 : scan bans 96 4 false [26, 7, 1, 0] 4836883870079234110128127 = true := by decide +kernel

theorem branch284 : scan bans 97 4 false [24, 7, 1, 0] 20070057552195992158207 = true := by decide +kernel

theorem branch244 : scan bans 92 3 false [18, 1, 0] 1872212887515809497663668223 = true := by decide +kernel

theorem branch252 : scan bans 92 4 false [20, 14, 1, 0] 1511735419438557846044671 = true := by decide +kernel

end RudinSmall.Dual
