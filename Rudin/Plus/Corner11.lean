module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece44 : probe bans 103 3 [7, 1, 0] 2616595928392616312485617598463 = true := by decide +kernel
theorem piece45 : probe bans 104 3 [6, 1, 0] 5428176280986639037102852931583 = true := by decide +kernel
theorem piece4 : probe bans 100 3 [10, 7, 0] 322959191713556058454018228223 = true := by decide +kernel

end RudinSmall.Plus.Corner
