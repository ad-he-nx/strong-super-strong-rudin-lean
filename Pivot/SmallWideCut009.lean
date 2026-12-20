module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch213 : scan bans 99 4 false [13, 7, 2, 0] 2418441935039617055064063 = true := by decide +kernel

theorem branch111 : scan bans 102 3 false [7, 4, 0] 396769721991819197990932840447 = true := by decide +kernel

end RudinSmall.Dual
