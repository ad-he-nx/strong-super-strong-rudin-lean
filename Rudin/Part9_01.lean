/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits9

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check9_3_5 : Row.Extension.branch 9 bits9 3 5 = true := by decide +kernel
theorem check9_1_6 : Row.Extension.branch 9 bits9 1 6 = true := by decide +kernel
theorem check9_3_8 : Row.Extension.branch 9 bits9 3 8 = true := by decide +kernel
theorem check9_1_10 : Row.Extension.branch 9 bits9 1 10 = true := by decide +kernel
theorem check9_2_5 : Row.Extension.branch 9 bits9 2 5 = true := by decide +kernel
theorem check9_3_11 : Row.Extension.branch 9 bits9 3 11 = true := by decide +kernel
theorem check9_2_6 : Row.Extension.branch 9 bits9 2 6 = true := by decide +kernel
theorem check9_2_7 : Row.Extension.branch 9 bits9 2 7 = true := by decide +kernel
theorem check9_1_9 : Row.Extension.branch 9 bits9 1 9 = true := by decide +kernel
theorem check9_2_8 : Row.Extension.branch 9 bits9 2 8 = true := by decide +kernel
theorem check9_3_10 : Row.Extension.branch 9 bits9 3 10 = true := by decide +kernel
theorem check9_2_11 : Row.Extension.branch 9 bits9 2 11 = true := by decide +kernel
theorem check9_2_4 : Row.Extension.branch 9 bits9 2 4 = true := by decide +kernel
theorem check9_4_7 : Row.Extension.branch 9 bits9 4 7 = true := by decide +kernel
theorem check9_4_11 : Row.Extension.branch 9 bits9 4 11 = true := by decide +kernel
theorem check9_1_11 : Row.Extension.branch 9 bits9 1 11 = true := by decide +kernel
theorem check9_5_8 : Row.Extension.branch 9 bits9 5 8 = true := by decide +kernel

end Rudin
