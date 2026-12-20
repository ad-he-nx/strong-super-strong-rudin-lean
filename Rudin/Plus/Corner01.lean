module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece0 : probe bans 101 1 [0] 1267650600228229401496703205375 = true := by decide +kernel
theorem piece38 : probe bans 97 3 [13, 1, 0] 44838216297385214216887074815 = true := by decide +kernel

end RudinSmall.Plus.Corner
