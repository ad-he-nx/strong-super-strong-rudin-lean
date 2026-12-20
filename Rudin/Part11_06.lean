/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_2_7 : Row.Extension.branch 11 bits11 2 7 = true := by decide +kernel
theorem check11_2_4 : Row.Extension.branch 11 bits11 2 4 = true := by decide +kernel
theorem check11_7_8 : Row.Extension.branch 11 bits11 7 8 = true := by decide +kernel
theorem check11_4_12 : Row.Extension.branch 11 bits11 4 12 = true := by decide +kernel

end Rudin
