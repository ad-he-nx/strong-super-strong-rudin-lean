/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits12

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check12_3_14 : Row.Extension.branch 12 bits12 3 14 = true := by decide +kernel
theorem check12_1_14 : Row.Extension.branch 12 bits12 1 14 = true := by decide +kernel
theorem check12_4_10 : Row.Extension.branch 12 bits12 4 10 = true := by decide +kernel
theorem check12_4_13 : Row.Extension.branch 12 bits12 4 13 = true := by decide +kernel
theorem check12_2_16 : Row.Extension.branch 12 bits12 2 16 = true := by decide +kernel

end Rudin
