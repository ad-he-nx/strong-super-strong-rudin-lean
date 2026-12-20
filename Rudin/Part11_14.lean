/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_1_9 : Row.Extension.branch 11 bits11 1 9 = true := by decide +kernel
theorem check11_3_7 : Row.Extension.branch 11 bits11 3 7 = true := by decide +kernel
theorem check11_3_11 : Row.Extension.branch 11 bits11 3 11 = true := by decide +kernel
theorem check11_5_12 : Row.Extension.branch 11 bits11 5 12 = true := by decide +kernel
theorem check11_2_8 : Row.Extension.branch 11 bits11 2 8 = true := by decide +kernel
theorem check11_2_10 : Row.Extension.branch 11 bits11 2 10 = true := by decide +kernel
theorem check11_8_10 : Row.Extension.branch 11 bits11 8 10 = true := by decide +kernel

end Rudin
