module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch311 : scan bans 102 4 false [15, 5, 1, 0] 9671676610112992210042879 = true := by decide +kernel

theorem branch324 : scan bans 100 5 false [39, 11, 4, 1, 0] 221067627161033097087 = true := by decide +kernel

theorem branch80 : scan bans 101 4 false [9, 8, 5, 0] 3246626956972881084415 = true := by decide +kernel

theorem branch4 : scan bans 97 3 false [13, 10, 0] 41588143783767269367582031871 = true := by decide +kernel

theorem branch235 : scan bans 102 4 false [24, 3, 2, 0] 374944854721140096877 = true := by decide +kernel

end RudinSmall.Dual
