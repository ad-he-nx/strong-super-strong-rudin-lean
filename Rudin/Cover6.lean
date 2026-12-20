/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Cover5
public import Rudin.List6

@[expose] public section


namespace Rudin
open Elliptic Elliptic.Tables

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem search6 : Row.check 6 list6 = true := by decide +kernel

theorem short6 : ShortExclusion 6 :=
  Row.exclude before6 checked6 (by decide) search6

theorem before7 : Before 7 := before6.extend short6

end Rudin

