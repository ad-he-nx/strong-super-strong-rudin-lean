/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits12

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check12_2_11 : Row.Extension.branch 12 bits12 2 11 = true := by decide +kernel
theorem check12_3_6 : Row.Extension.branch 12 bits12 3 6 = true := by decide +kernel
theorem check12_5_15 : Row.Extension.branch 12 bits12 5 15 = true := by decide +kernel
theorem check12_4_12 : Row.Extension.branch 12 bits12 4 12 = true := by decide +kernel

end Rudin
