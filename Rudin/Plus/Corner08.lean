module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece2 : probe bans 102 2 [8, 0] 2535301200456458802993406410751 = true := by decide +kernel
theorem piece11 : probe bans 102 3 [8, 5, 0] 1358255060478297165433759858687 = true := by decide +kernel

end RudinSmall.Plus.Corner
