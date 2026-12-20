/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_4_11 : Row.Extension.branch 11 bits11 4 11 = true := by decide +kernel
theorem check11_2_11 : Row.Extension.branch 11 bits11 2 11 = true := by decide +kernel
theorem check11_5_7 : Row.Extension.branch 11 bits11 5 7 = true := by decide +kernel
theorem check11_4_8 : Row.Extension.branch 11 bits11 4 8 = true := by decide +kernel

end Rudin
