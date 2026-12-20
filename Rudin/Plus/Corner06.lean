module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece20 : probe bans 102 2 [3, 0] 2535301200456458802993406410751 = true := by decide +kernel
theorem piece9 : probe bans 100 3 [10, 5, 0] 578312756394830429842659327471 = true := by decide +kernel

end RudinSmall.Plus.Corner
