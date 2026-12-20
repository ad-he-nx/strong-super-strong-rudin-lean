/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_6_12 : Row.Extension.branch 11 bits11 6 12 = true := by decide +kernel
theorem check11_8_12 : Row.Extension.branch 11 bits11 8 12 = true := by decide +kernel
theorem check11_6_8 : Row.Extension.branch 11 bits11 6 8 = true := by decide +kernel
theorem check11_7_14 : Row.Extension.branch 11 bits11 7 14 = true := by decide +kernel
theorem check11_4_14 : Row.Extension.branch 11 bits11 4 14 = true := by decide +kernel
theorem check11_3_15 : Row.Extension.branch 11 bits11 3 15 = true := by decide +kernel
theorem check11_6_15 : Row.Extension.branch 11 bits11 6 15 = true := by decide +kernel
theorem check11_6_10 : Row.Extension.branch 11 bits11 6 10 = true := by decide +kernel
theorem check11_3_4 : Row.Extension.branch 11 bits11 3 4 = true := by decide +kernel
theorem check11_8_11 : Row.Extension.branch 11 bits11 8 11 = true := by decide +kernel
theorem check11_8_13 : Row.Extension.branch 11 bits11 8 13 = true := by decide +kernel
theorem check11_9_13 : Row.Extension.branch 11 bits11 9 13 = true := by decide +kernel
theorem check11_5_6 : Row.Extension.branch 11 bits11 5 6 = true := by decide +kernel
theorem check11_10_13 : Row.Extension.branch 11 bits11 10 13 = true := by decide +kernel
theorem check11_7_15 : Row.Extension.branch 11 bits11 7 15 = true := by decide +kernel
theorem check11_10_11 : Row.Extension.branch 11 bits11 10 11 = true := by decide +kernel
theorem check11_8_15 : Row.Extension.branch 11 bits11 8 15 = true := by decide +kernel
theorem check11_9_10 : Row.Extension.branch 11 bits11 9 10 = true := by decide +kernel
theorem check11_10_15 : Row.Extension.branch 11 bits11 10 15 = true := by decide +kernel
theorem check11_6_14 : Row.Extension.branch 11 bits11 6 14 = true := by decide +kernel
theorem check11_8_14 : Row.Extension.branch 11 bits11 8 14 = true := by decide +kernel
theorem check11_9_15 : Row.Extension.branch 11 bits11 9 15 = true := by decide +kernel
theorem check11_9_12 : Row.Extension.branch 11 bits11 9 12 = true := by decide +kernel
theorem check11_10_14 : Row.Extension.branch 11 bits11 10 14 = true := by decide +kernel

end Rudin
