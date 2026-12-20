/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Third

@[expose] public section


namespace Rudin
open Elliptic

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

private theorem piece2_5_0 : Row.Extension.portion 2 5 6 6 = true := by decide +kernel
private theorem piece2_5_1 : Row.Extension.portion 2 5 12 1 = true := by decide +kernel
private theorem piece2_5_2 : Row.Extension.portion 2 5 13 9 = true := by decide +kernel

theorem check12_2_5 : Row.Extension.branch 12 bits12 2 5 = true :=
  Row.Extension.portion_branch (lo:=6) (w:=16) (by decide) (by decide)
    (Row.Extension.join (Row.Extension.join piece2_5_0 piece2_5_1) piece2_5_2)

end Rudin
