/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_4_13 : Row.Extension.branch 11 bits11 4 13 = true := by decide +kernel
theorem check11_2_12 : Row.Extension.branch 11 bits11 2 12 = true := by decide +kernel
theorem check11_3_12 : Row.Extension.branch 11 bits11 3 12 = true := by decide +kernel
theorem check11_2_15 : Row.Extension.branch 11 bits11 2 15 = true := by decide +kernel
theorem check11_6_7 : Row.Extension.branch 11 bits11 6 7 = true := by decide +kernel
theorem check11_5_9 : Row.Extension.branch 11 bits11 5 9 = true := by decide +kernel
theorem check11_4_5 : Row.Extension.branch 11 bits11 4 5 = true := by decide +kernel
theorem check11_5_13 : Row.Extension.branch 11 bits11 5 13 = true := by decide +kernel
theorem check11_7_12 : Row.Extension.branch 11 bits11 7 12 = true := by decide +kernel
theorem check11_7_11 : Row.Extension.branch 11 bits11 7 11 = true := by decide +kernel
theorem check11_2_14 : Row.Extension.branch 11 bits11 2 14 = true := by decide +kernel
theorem check11_7_13 : Row.Extension.branch 11 bits11 7 13 = true := by decide +kernel
theorem check11_5_14 : Row.Extension.branch 11 bits11 5 14 = true := by decide +kernel
theorem check11_4_15 : Row.Extension.branch 11 bits11 4 15 = true := by decide +kernel
theorem check11_6_9 : Row.Extension.branch 11 bits11 6 9 = true := by decide +kernel
theorem check11_10_12 : Row.Extension.branch 11 bits11 10 12 = true := by decide +kernel

end Rudin
