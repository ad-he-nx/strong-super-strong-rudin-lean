/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits11

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check11_3_5 : Row.Extension.branch 11 bits11 3 5 = true := by decide +kernel
theorem check11_2_6 : Row.Extension.branch 11 bits11 2 6 = true := by decide +kernel
theorem check11_5_15 : Row.Extension.branch 11 bits11 5 15 = true := by decide +kernel

end Rudin
