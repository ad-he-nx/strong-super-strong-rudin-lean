/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Third

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

private theorem piece1_2_0 : Row.Extension.portion 1 2 3 4 = true := by decide +kernel
private theorem piece1_2_1 : Row.Extension.portion 1 2 7 1 = true := by decide +kernel
private theorem piece1_2_2 : Row.Extension.portion 1 2 8 14 = true := by decide +kernel

theorem check12_1_2 : Row.Extension.branch 12 bits12 1 2 = true :=
  Row.Extension.portion_branch (lo:=3) (w:=19) (by decide) (by decide)
    (Row.Extension.join (Row.Extension.join piece1_2_0 piece1_2_1) piece1_2_2)

end Rudin
