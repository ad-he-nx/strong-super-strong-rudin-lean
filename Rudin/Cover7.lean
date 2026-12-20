/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Cover6
public import Rudin.List7

@[expose] public section


namespace Rudin
open Elliptic Elliptic.Tables

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem search7 : Row.check 7 list7 = true := by decide +kernel

theorem short7 : ShortExclusion 7 :=
  Row.exclude before7 checked7 (by decide) search7

theorem before8 : Before 8 := before7.extend short7

end Rudin

