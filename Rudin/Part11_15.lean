/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_4_6 : Row.Extension.branch 11 bits11 4 6 = true := by decide +kernel
theorem check11_6_11 : Row.Extension.branch 11 bits11 6 11 = true := by decide +kernel
theorem check11_1_14 : Row.Extension.branch 11 bits11 1 14 = true := by decide +kernel
theorem check11_3_13 : Row.Extension.branch 11 bits11 3 13 = true := by decide +kernel
theorem check11_3_14 : Row.Extension.branch 11 bits11 3 14 = true := by decide +kernel
theorem check11_4_9 : Row.Extension.branch 11 bits11 4 9 = true := by decide +kernel
theorem check11_7_9 : Row.Extension.branch 11 bits11 7 9 = true := by decide +kernel
theorem check11_4_10 : Row.Extension.branch 11 bits11 4 10 = true := by decide +kernel
theorem check11_5_11 : Row.Extension.branch 11 bits11 5 11 = true := by decide +kernel

end Rudin
