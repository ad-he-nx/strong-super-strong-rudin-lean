module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece1 : probe bans 101 2 [9, 0] 1267650600228229401496703205375 = true := by decide +kernel
theorem piece46 : probe bans 105 3 [5, 1, 0] 15234642398303103164329307930623 = true := by decide +kernel

end RudinSmall.Plus.Corner
