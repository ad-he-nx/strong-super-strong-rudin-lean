module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch78 : scan bans 100 3 false [8, 5, 0] 11376297735803426343512702975 = true := by decide +kernel

theorem branch154 : scan bans 100 3 false [7, 3, 0] 2496814329189321687030562815 = true := by decide +kernel

theorem branch290 : scan bans 100 4 false [19, 7, 1, 0] 782665621113959051254 = true := by decide +kernel

end RudinSmall.Dual
