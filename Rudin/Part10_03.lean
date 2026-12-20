/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits10

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check10_2_9 : Row.Extension.branch 10 bits10 2 9 = true := by decide +kernel
theorem check10_2_5 : Row.Extension.branch 10 bits10 2 5 = true := by decide +kernel
theorem check10_1_4 : Row.Extension.branch 10 bits10 1 4 = true := by decide +kernel
theorem check10_3_5 : Row.Extension.branch 10 bits10 3 5 = true := by decide +kernel
theorem check10_3_13 : Row.Extension.branch 10 bits10 3 13 = true := by decide +kernel

end Rudin
