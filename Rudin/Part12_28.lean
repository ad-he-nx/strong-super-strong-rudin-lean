/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits12

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check12_3_4 : Row.Extension.branch 12 bits12 3 4 = true := by decide +kernel
theorem check12_4_8 : Row.Extension.branch 12 bits12 4 8 = true := by decide +kernel
theorem check12_2_14 : Row.Extension.branch 12 bits12 2 14 = true := by decide +kernel
theorem check12_4_15 : Row.Extension.branch 12 bits12 4 15 = true := by decide +kernel
theorem check12_1_16 : Row.Extension.branch 12 bits12 1 16 = true := by decide +kernel
theorem check12_3_16 : Row.Extension.branch 12 bits12 3 16 = true := by decide +kernel
theorem check12_4_14 : Row.Extension.branch 12 bits12 4 14 = true := by decide +kernel
theorem check12_5_16 : Row.Extension.branch 12 bits12 5 16 = true := by decide +kernel
theorem check12_4_16 : Row.Extension.branch 12 bits12 4 16 = true := by decide +kernel
theorem check12_3_15 : Row.Extension.branch 12 bits12 3 15 = true := by decide +kernel

end Rudin
