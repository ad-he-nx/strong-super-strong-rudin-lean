/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Third

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

private theorem piece1_3_0 : Row.Extension.portion 1 3 4 2 = true := by decide +kernel
private theorem piece1_3_1 : Row.Extension.portion 1 3 6 1 = true := by decide +kernel
private theorem piece1_3_2 : Row.Extension.portion 1 3 7 3 = true := by decide +kernel
private theorem piece1_3_3 : Row.Extension.portion 1 3 10 1 = true := by decide +kernel
private theorem piece1_3_4 : Row.Extension.portion 1 3 11 3 = true := by decide +kernel
private theorem piece1_3_5 : Row.Extension.portion 1 3 14 1 = true := by decide +kernel
private theorem piece1_3_6 : Row.Extension.portion 1 3 15 7 = true := by decide +kernel

theorem check12_1_3 : Row.Extension.branch 12 bits12 1 3 = true :=
  Row.Extension.portion_branch (lo:=4) (w:=18) (by decide) (by decide)
    (Row.Extension.join (Row.Extension.join (Row.Extension.join (Row.Extension.join (Row.Extension.join (Row.Extension.join piece1_3_0 piece1_3_1) piece1_3_2) piece1_3_3) piece1_3_4) piece1_3_5) piece1_3_6)

end Rudin
