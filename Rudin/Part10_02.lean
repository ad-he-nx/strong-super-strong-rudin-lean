/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits10

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check10_1_5 : Row.Extension.branch 10 bits10 1 5 = true := by decide +kernel
theorem check10_1_8 : Row.Extension.branch 10 bits10 1 8 = true := by decide +kernel
theorem check10_2_12 : Row.Extension.branch 10 bits10 2 12 = true := by decide +kernel
theorem check10_3_9 : Row.Extension.branch 10 bits10 3 9 = true := by decide +kernel
theorem check10_2_3 : Row.Extension.branch 10 bits10 2 3 = true := by decide +kernel

end Rudin
