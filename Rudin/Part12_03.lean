/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Third

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

private theorem piece1_6_0 : Row.Extension.portion 1 6 7 4 = true := by decide +kernel
private theorem piece1_6_1 : Row.Extension.portion 1 6 11 1 = true := by decide +kernel
private theorem piece1_6_2 : Row.Extension.portion 1 6 12 3 = true := by decide +kernel
private theorem piece1_6_3 : Row.Extension.portion 1 6 15 7 = true := by decide +kernel

theorem check12_1_6 : Row.Extension.branch 12 bits12 1 6 = true :=
  Row.Extension.portion_branch (lo:=7) (w:=15) (by decide) (by decide)
    (Row.Extension.join (Row.Extension.join (Row.Extension.join piece1_6_0 piece1_6_1) piece1_6_2) piece1_6_3)

end Rudin
