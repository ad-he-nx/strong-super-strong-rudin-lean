module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece47 : probe bans 106 3 [4, 1, 0] 21919067941433892760291605741567 = true := by decide +kernel
theorem piece49 : probe bans 108 3 [2, 1, 0] 81310619811489672564156722577407 = true := by decide +kernel
theorem piece12 : probe bans 103 3 [7, 5, 0] 495306033088750097749084471295 = true := by decide +kernel

end RudinSmall.Plus.Corner
