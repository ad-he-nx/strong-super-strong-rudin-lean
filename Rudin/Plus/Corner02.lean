module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece8 : probe bans 100 2 [5, 0] 633825300114114700748351602687 = true := by decide +kernel
theorem piece17 : probe bans 103 3 [7, 4, 0] 1030595022105933898739284443135 = true := by decide +kernel

end RudinSmall.Plus.Corner
