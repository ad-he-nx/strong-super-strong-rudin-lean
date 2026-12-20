module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece37 : probe bans 96 3 [14, 1, 0] 24630629266108609381120606207 = true := by decide +kernel
theorem piece35 : probe bans 107 3 [3, 2, 0] 20284181945571623264753113104383 = true := by decide +kernel
theorem piece43 : probe bans 102 3 [8, 1, 0] 1278214123204524788180607565823 = true := by decide +kernel
theorem piece15 : probe bans 101 3 [9, 4, 0] 94269327136370857302057549823 = true := by decide +kernel

end RudinSmall.Plus.Corner
