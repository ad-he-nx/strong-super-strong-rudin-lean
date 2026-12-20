/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits10

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check10_1_3 : Row.Extension.branch 10 bits10 1 3 = true := by decide +kernel
theorem check10_1_6 : Row.Extension.branch 10 bits10 1 6 = true := by decide +kernel
theorem check10_2_6 : Row.Extension.branch 10 bits10 2 6 = true := by decide +kernel

end Rudin
