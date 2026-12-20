/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_2_13 : Row.Extension.branch 11 bits11 2 13 = true := by decide +kernel
theorem check11_4_7 : Row.Extension.branch 11 bits11 4 7 = true := by decide +kernel
theorem check11_1_11 : Row.Extension.branch 11 bits11 1 11 = true := by decide +kernel
theorem check11_1_13 : Row.Extension.branch 11 bits11 1 13 = true := by decide +kernel
theorem check11_3_6 : Row.Extension.branch 11 bits11 3 6 = true := by decide +kernel

end Rudin
