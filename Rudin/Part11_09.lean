/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_1_8 : Row.Extension.branch 11 bits11 1 8 = true := by decide +kernel
theorem check11_1_12 : Row.Extension.branch 11 bits11 1 12 = true := by decide +kernel
theorem check11_1_15 : Row.Extension.branch 11 bits11 1 15 = true := by decide +kernel

end Rudin
