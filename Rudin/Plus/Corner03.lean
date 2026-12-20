module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece3 : probe bans 100 2 [7, 0] 633825300114114700748351602687 = true := by decide +kernel
theorem piece29 : probe bans 101 3 [9, 2, 0] 327943026183849230183906148351 = true := by decide +kernel

end RudinSmall.Plus.Corner
