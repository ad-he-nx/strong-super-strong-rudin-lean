module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece36 : probe bans 96 2 [1, 0] 39614081257132168796771975167 = true := by decide +kernel
theorem piece31 : probe bans 103 3 [7, 2, 0] 1512003017298803041752976457727 = true := by decide +kernel

end RudinSmall.Plus.Corner
