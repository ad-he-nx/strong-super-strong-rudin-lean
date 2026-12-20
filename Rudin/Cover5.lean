/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ShortSearch
public import Rudin.List5

@[expose] public section


namespace Rudin
open Elliptic Elliptic.Tables

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem before5 : Before 5 := by
  intro j hj hu
  rw [show j=4 by omega]
  exact short_four

theorem search5 : Row.check 5 list5 = true := by decide +kernel

theorem short5 : ShortExclusion 5 :=
  Row.exclude before5 checked5 (by decide) search5

theorem before6 : Before 6 := before5.extend short5

end Rudin

