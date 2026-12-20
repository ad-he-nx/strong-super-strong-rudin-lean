/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits10

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check10_1_7 : Row.Extension.branch 10 bits10 1 7 = true := by decide +kernel
theorem check10_1_2 : Row.Extension.branch 10 bits10 1 2 = true := by decide +kernel
theorem check10_1_12 : Row.Extension.branch 10 bits10 1 12 = true := by decide +kernel

end Rudin
