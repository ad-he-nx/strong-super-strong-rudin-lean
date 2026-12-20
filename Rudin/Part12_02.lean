/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Third

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

private theorem piece1_5_0 : Row.Extension.portion 1 5 6 1 = true := by decide +kernel
private theorem piece1_5_1 : Row.Extension.portion 1 5 7 1 = true := by decide +kernel
private theorem piece1_5_2 : Row.Extension.portion 1 5 8 4 = true := by decide +kernel
private theorem piece1_5_3 : Row.Extension.portion 1 5 12 3 = true := by decide +kernel
private theorem piece1_5_4 : Row.Extension.portion 1 5 15 7 = true := by decide +kernel

theorem check12_1_5 : Row.Extension.branch 12 bits12 1 5 = true :=
  Row.Extension.portion_branch (lo:=6) (w:=16) (by decide) (by decide)
    (Row.Extension.join (Row.Extension.join (Row.Extension.join (Row.Extension.join piece1_5_0 piece1_5_1) piece1_5_2) piece1_5_3) piece1_5_4)

end Rudin
