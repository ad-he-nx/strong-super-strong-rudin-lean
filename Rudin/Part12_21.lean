/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits12

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check12_5_10 : Row.Extension.branch 12 bits12 5 10 = true := by decide +kernel
theorem check12_4_7 : Row.Extension.branch 12 bits12 4 7 = true := by decide +kernel
theorem check12_5_6 : Row.Extension.branch 12 bits12 5 6 = true := by decide +kernel

end Rudin
