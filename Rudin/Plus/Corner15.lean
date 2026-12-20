module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece21 : probe bans 102 3 [8, 3, 0] 435949895688222613741712179199 = true := by decide +kernel
theorem piece40 : probe bans 99 3 [11, 1, 0] 241186204340958494566673022975 = true := by decide +kernel
theorem piece18 : probe bans 104 3 [6, 4, 0] 951145367017556935683638034431 = true := by decide +kernel
theorem piece6 : probe bans 102 3 [8, 7, 0] 67469896165493999996921446399 = true := by decide +kernel
theorem piece5 : probe bans 101 3 [9, 7, 0] 333713102797566438471769260031 = true := by decide +kernel
theorem piece10 : probe bans 101 3 [9, 5, 0] 59426286974038891869610442751 = true := by decide +kernel

end RudinSmall.Plus.Corner
