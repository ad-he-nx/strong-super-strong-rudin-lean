module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch65 : scan bans 95 3 false [15, 5, 0] 2140186506023499541643771903 = true := by decide +kernel

theorem branch352 : scan bans 105 5 false [31, 12, 2, 1, 0] 19146960779446281306111 = true := by decide +kernel

theorem branch133 : scan bans 95 4 false [16, 13, 3, 0] 2361183241434822606847 = true := by decide +kernel

theorem branch57 : scan bans 100 4 false [13, 9, 6, 0] 4775076048858651220975 = true := by decide +kernel

end RudinSmall.Dual
