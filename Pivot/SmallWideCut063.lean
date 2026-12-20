module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch314 : scan bans 104 4 false [6, 5, 1, 0] 590295810358705651711 = true := by decide +kernel

theorem branch31 : scan bans 96 3 false [14, 7, 0] 14625370729878481687816173567 = true := by decide +kernel

theorem branch191 : scan bans 93 4 false [24, 11, 2, 0] 3400497588099197939220479 = true := by decide +kernel

end RudinSmall.Dual
