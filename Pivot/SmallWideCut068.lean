module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch12 : scan bans 97 3 false [13, 9, 0] 5506201399979038970023510015 = true := by decide +kernel

theorem branch115 : scan bans 102 4 false [11, 6, 4, 0] 309486476298470114138783743 = true := by decide +kernel

theorem branch278 : scan bans 99 3 false [8, 1, 0] 41032642369654347261804543 = true := by decide +kernel

end RudinSmall.Dual
