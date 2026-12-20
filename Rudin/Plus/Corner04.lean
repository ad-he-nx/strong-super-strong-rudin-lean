module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece14 : probe bans 101 2 [4, 0] 1267650600228229401496703205375 = true := by decide +kernel
theorem piece41 : probe bans 100 3 [10, 1, 0] 361642313316100840056535646207 = true := by decide +kernel

end RudinSmall.Plus.Corner
