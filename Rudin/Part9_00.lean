/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits9

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem check9_1_7 : Row.Extension.branch 9 bits9 1 7 = true := by decide +kernel
theorem check9_1_3 : Row.Extension.branch 9 bits9 1 3 = true := by decide +kernel
theorem check9_1_8 : Row.Extension.branch 9 bits9 1 8 = true := by decide +kernel
theorem check9_1_5 : Row.Extension.branch 9 bits9 1 5 = true := by decide +kernel
theorem check9_2_9 : Row.Extension.branch 9 bits9 2 9 = true := by decide +kernel
theorem check9_1_2 : Row.Extension.branch 9 bits9 1 2 = true := by decide +kernel
theorem check9_2_10 : Row.Extension.branch 9 bits9 2 10 = true := by decide +kernel
theorem check9_4_5 : Row.Extension.branch 9 bits9 4 5 = true := by decide +kernel
theorem check9_6_8 : Row.Extension.branch 9 bits9 6 8 = true := by decide +kernel

end Rudin
