/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits10

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check10_1_10 : Row.Extension.branch 10 bits10 1 10 = true := by decide +kernel
theorem check10_3_8 : Row.Extension.branch 10 bits10 3 8 = true := by decide +kernel
theorem check10_2_4 : Row.Extension.branch 10 bits10 2 4 = true := by decide +kernel
theorem check10_2_7 : Row.Extension.branch 10 bits10 2 7 = true := by decide +kernel
theorem check10_1_9 : Row.Extension.branch 10 bits10 1 9 = true := by decide +kernel
theorem check10_2_8 : Row.Extension.branch 10 bits10 2 8 = true := by decide +kernel
theorem check10_2_13 : Row.Extension.branch 10 bits10 2 13 = true := by decide +kernel
theorem check10_4_12 : Row.Extension.branch 10 bits10 4 12 = true := by decide +kernel

end Rudin
