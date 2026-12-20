/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_20 : Pattern := ⟨2,3,20,by decide,by decide,by decide⟩

theorem ready2_3_20 : c2_3_20.Ready 43 :=
  c2_3_20.fastReady_sound (d:=15) (g:=2) (j:=2) (L:=3) (mods:=[3, 5, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_20x1 : Row.Valid 9 51 ⟨2,3,20⟩ :=
  Row.certifyTrial (d:=1) ready2_3_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
