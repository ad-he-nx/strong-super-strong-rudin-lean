/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits9

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check9_7_8 : Row.Extension.branch 9 bits9 7 8 = true := by decide +kernel
theorem check9_1_4 : Row.Extension.branch 9 bits9 1 4 = true := by decide +kernel
theorem check9_3_7 : Row.Extension.branch 9 bits9 3 7 = true := by decide +kernel
theorem check9_4_9 : Row.Extension.branch 9 bits9 4 9 = true := by decide +kernel
theorem check9_1_12 : Row.Extension.branch 9 bits9 1 12 = true := by decide +kernel
theorem check9_7_10 : Row.Extension.branch 9 bits9 7 10 = true := by decide +kernel
theorem check9_7_9 : Row.Extension.branch 9 bits9 7 9 = true := by decide +kernel
theorem check9_6_11 : Row.Extension.branch 9 bits9 6 11 = true := by decide +kernel
theorem check9_5_12 : Row.Extension.branch 9 bits9 5 12 = true := by decide +kernel
theorem check9_2_12 : Row.Extension.branch 9 bits9 2 12 = true := by decide +kernel
theorem check9_6_7 : Row.Extension.branch 9 bits9 6 7 = true := by decide +kernel
theorem check9_5_7 : Row.Extension.branch 9 bits9 5 7 = true := by decide +kernel
theorem check9_5_9 : Row.Extension.branch 9 bits9 5 9 = true := by decide +kernel
theorem check9_5_10 : Row.Extension.branch 9 bits9 5 10 = true := by decide +kernel
theorem check9_5_11 : Row.Extension.branch 9 bits9 5 11 = true := by decide +kernel
theorem check9_6_9 : Row.Extension.branch 9 bits9 6 9 = true := by decide +kernel
theorem check9_7_11 : Row.Extension.branch 9 bits9 7 11 = true := by decide +kernel
theorem check9_2_3 : Row.Extension.branch 9 bits9 2 3 = true := by decide +kernel
theorem check9_8_11 : Row.Extension.branch 9 bits9 8 11 = true := by decide +kernel
theorem check9_3_4 : Row.Extension.branch 9 bits9 3 4 = true := by decide +kernel
theorem check9_4_10 : Row.Extension.branch 9 bits9 4 10 = true := by decide +kernel
theorem check9_3_6 : Row.Extension.branch 9 bits9 3 6 = true := by decide +kernel
theorem check9_4_12 : Row.Extension.branch 9 bits9 4 12 = true := by decide +kernel
theorem check9_4_8 : Row.Extension.branch 9 bits9 4 8 = true := by decide +kernel
theorem check9_6_12 : Row.Extension.branch 9 bits9 6 12 = true := by decide +kernel
theorem check9_8_10 : Row.Extension.branch 9 bits9 8 10 = true := by decide +kernel
theorem check9_7_12 : Row.Extension.branch 9 bits9 7 12 = true := by decide +kernel
theorem check9_3_12 : Row.Extension.branch 9 bits9 3 12 = true := by decide +kernel
theorem check9_3_9 : Row.Extension.branch 9 bits9 3 9 = true := by decide +kernel
theorem check9_8_9 : Row.Extension.branch 9 bits9 8 9 = true := by decide +kernel
theorem check9_6_10 : Row.Extension.branch 9 bits9 6 10 = true := by decide +kernel
theorem check9_4_6 : Row.Extension.branch 9 bits9 4 6 = true := by decide +kernel
theorem check9_8_12 : Row.Extension.branch 9 bits9 8 12 = true := by decide +kernel
theorem check9_5_6 : Row.Extension.branch 9 bits9 5 6 = true := by decide +kernel

end Rudin
