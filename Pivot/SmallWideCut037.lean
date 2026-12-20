module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch6 : scan bans 99 3 false [11, 10, 0] 162641290928014237645110509567 = true := by decide +kernel

theorem branch178 : scan bans 94 4 false [17, 15, 2, 0] 80394452448088378176438271 = true := by decide +kernel

theorem branch261 : scan bans 95 4 false [15, 12, 1, 0] 9690717950943432512297837 = true := by decide +kernel

end RudinSmall.Dual
