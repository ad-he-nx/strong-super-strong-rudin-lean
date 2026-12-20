/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits10

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check10_4_6 : Row.Extension.branch 10 bits10 4 6 = true := by decide +kernel
theorem check10_4_5 : Row.Extension.branch 10 bits10 4 5 = true := by decide +kernel

end Rudin
