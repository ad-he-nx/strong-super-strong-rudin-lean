/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_7_26 : Pattern := ⟨3,7,26,by decide,by decide,by decide⟩

theorem ready3_7_26 : c3_7_26.Ready 42 :=
  c3_7_26.prepare (d:=182) (g:=1) (j:=2) (L:=3) (mods:=[7, 3, 8, 9, 19, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_7_26x1 : Row.Valid 11 51 ⟨3,7,26⟩ :=
  Row.certifyTrial (d:=1) ready3_7_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
