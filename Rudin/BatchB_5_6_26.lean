/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_26 : Pattern := ⟨5,6,26,by decide,by decide,by decide⟩

theorem ready5_6_26 : c5_6_26.Ready 49 :=
  c5_6_26.prepare (d:=39) (g:=2) (j:=2) (L:=3) (mods:=[3, 5, 8, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_6_26x1 : Row.Valid 11 51 ⟨5,6,26⟩ :=
  Row.certifyTrial (d:=1) ready5_6_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
