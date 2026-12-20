/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Third

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

private theorem piece1_7_0 : Row.Extension.portion 1 7 8 1 = true := by decide +kernel
private theorem piece1_7_1 : Row.Extension.portion 1 7 9 3 = true := by decide +kernel
private theorem piece1_7_2 : Row.Extension.portion 1 7 12 1 = true := by decide +kernel
private theorem piece1_7_3 : Row.Extension.portion 1 7 13 1 = true := by decide +kernel
private theorem piece1_7_4 : Row.Extension.portion 1 7 14 4 = true := by decide +kernel
private theorem piece1_7_5 : Row.Extension.portion 1 7 18 4 = true := by decide +kernel

theorem check12_1_7 : Row.Extension.branch 12 bits12 1 7 = true :=
  Row.Extension.portion_branch (lo:=8) (w:=14) (by decide) (by decide)
    (Row.Extension.join (Row.Extension.join (Row.Extension.join (Row.Extension.join (Row.Extension.join piece1_7_0 piece1_7_1) piece1_7_2) piece1_7_3) piece1_7_4) piece1_7_5)

end Rudin
