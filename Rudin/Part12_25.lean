/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits12

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check12_2_3 : Row.Extension.branch 12 bits12 2 3 = true := by decide +kernel
theorem check12_3_13 : Row.Extension.branch 12 bits12 3 13 = true := by decide +kernel
theorem check12_2_12 : Row.Extension.branch 12 bits12 2 12 = true := by decide +kernel
theorem check12_5_14 : Row.Extension.branch 12 bits12 5 14 = true := by decide +kernel

end Rudin
