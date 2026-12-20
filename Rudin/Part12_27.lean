/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits12

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check12_5_11 : Row.Extension.branch 12 bits12 5 11 = true := by decide +kernel
theorem check12_1_15 : Row.Extension.branch 12 bits12 1 15 = true := by decide +kernel
theorem check12_3_9 : Row.Extension.branch 12 bits12 3 9 = true := by decide +kernel
theorem check12_5_9 : Row.Extension.branch 12 bits12 5 9 = true := by decide +kernel
theorem check12_4_5 : Row.Extension.branch 12 bits12 4 5 = true := by decide +kernel
theorem check12_5_13 : Row.Extension.branch 12 bits12 5 13 = true := by decide +kernel

end Rudin
