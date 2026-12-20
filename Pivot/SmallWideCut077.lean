module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch50 : scan bans 96 3 false [13, 6, 0] 1920698604787052862483988479 = true := by decide +kernel

theorem branch342 : scan bans 106 4 false [4, 3, 1, 0] 295147905179352825855 = true := by decide +kernel

theorem branch277 : scan bans 100 4 false [10, 9, 1, 0] 590295810358705651711 = true := by decide +kernel

theorem branch99 : scan bans 97 4 false [15, 11, 4, 0] 2475881185375404972371345407 = true := by decide +kernel

end RudinSmall.Dual
