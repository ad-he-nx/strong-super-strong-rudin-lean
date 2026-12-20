module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece26 : probe bans 99 2 [2, 0] 316912650057057350374175801343 = true := by decide +kernel
theorem piece25 : probe bans 106 3 [4, 3, 0] 5070603298162549351219403423743 = true := by decide +kernel
theorem piece32 : probe bans 104 3 [6, 2, 0] 7686451422064693144355510157311 = true := by decide +kernel
theorem piece28 : probe bans 100 3 [10, 2, 0] 283798695525061321041192681471 = true := by decide +kernel
theorem piece16 : probe bans 102 3 [8, 4, 0] 164801697261108532858048208381 = true := by decide +kernel

end RudinSmall.Plus.Corner
