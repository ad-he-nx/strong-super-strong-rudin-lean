module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch41 : scan bans 101 3 false [9, 7, 0] 333713102797566438471769260031 = true := by decide +kernel

theorem branch100 : scan bans 98 4 false [14, 11, 4, 0] 377222917657649550949613567 = true := by decide +kernel

end RudinSmall.Dual
