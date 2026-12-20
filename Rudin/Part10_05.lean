/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits10

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check10_4_7 : Row.Extension.branch 10 bits10 4 7 = true := by decide +kernel
theorem check10_3_10 : Row.Extension.branch 10 bits10 3 10 = true := by decide +kernel
theorem check10_1_11 : Row.Extension.branch 10 bits10 1 11 = true := by decide +kernel
theorem check10_3_11 : Row.Extension.branch 10 bits10 3 11 = true := by decide +kernel
theorem check10_3_7 : Row.Extension.branch 10 bits10 3 7 = true := by decide +kernel
theorem check10_2_11 : Row.Extension.branch 10 bits10 2 11 = true := by decide +kernel
theorem check10_4_11 : Row.Extension.branch 10 bits10 4 11 = true := by decide +kernel
theorem check10_2_10 : Row.Extension.branch 10 bits10 2 10 = true := by decide +kernel
theorem check10_4_9 : Row.Extension.branch 10 bits10 4 9 = true := by decide +kernel
theorem check10_3_4 : Row.Extension.branch 10 bits10 3 4 = true := by decide +kernel
theorem check10_1_13 : Row.Extension.branch 10 bits10 1 13 = true := by decide +kernel
theorem check10_4_13 : Row.Extension.branch 10 bits10 4 13 = true := by decide +kernel
theorem check10_3_6 : Row.Extension.branch 10 bits10 3 6 = true := by decide +kernel
theorem check10_4_10 : Row.Extension.branch 10 bits10 4 10 = true := by decide +kernel
theorem check10_3_12 : Row.Extension.branch 10 bits10 3 12 = true := by decide +kernel
theorem check10_4_8 : Row.Extension.branch 10 bits10 4 8 = true := by decide +kernel

end Rudin
