/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_1_10 : Row.Extension.branch 11 bits11 1 10 = true := by decide +kernel
theorem check11_3_8 : Row.Extension.branch 11 bits11 3 8 = true := by decide +kernel
theorem check11_7_10 : Row.Extension.branch 11 bits11 7 10 = true := by decide +kernel
theorem check11_8_9 : Row.Extension.branch 11 bits11 8 9 = true := by decide +kernel

end Rudin
