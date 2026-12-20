/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_2_9 : Row.Extension.branch 11 bits11 2 9 = true := by decide +kernel
theorem check11_2_3 : Row.Extension.branch 11 bits11 2 3 = true := by decide +kernel
theorem check11_5_8 : Row.Extension.branch 11 bits11 5 8 = true := by decide +kernel
theorem check11_5_10 : Row.Extension.branch 11 bits11 5 10 = true := by decide +kernel
theorem check11_9_14 : Row.Extension.branch 11 bits11 9 14 = true := by decide +kernel

end Rudin
