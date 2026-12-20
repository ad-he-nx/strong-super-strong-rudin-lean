module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece34 : probe bans 106 3 [4, 2, 0] 10479298451312341780547153952767 = true := by decide +kernel
theorem piece27 : probe bans 99 3 [11, 2, 0] 105344415809614167630082473983 = true := by decide +kernel
theorem piece48 : probe bans 107 3 [3, 1, 0] 40630134192309928055849451782143 = true := by decide +kernel
theorem piece33 : probe bans 105 3 [5, 2, 0] 5111000197847405476081370660863 = true := by decide +kernel

end RudinSmall.Plus.Corner
