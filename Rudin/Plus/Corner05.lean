module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece7 : probe bans 104 2 [6, 0] 10141204801825835211973625643007 = true := by decide +kernel
theorem piece39 : probe bans 98 3 [12, 1, 0] 141143207460272775535450390527 = true := by decide +kernel

end RudinSmall.Plus.Corner
