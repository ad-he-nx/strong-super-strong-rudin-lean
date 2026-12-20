/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_12 : Pattern := ⟨2,3,12,by decide,by decide,by decide⟩

theorem ready2_3_12 : c2_3_12.Ready 41 :=
  c2_3_12.fastReady_sound (d:=1) (g:=6) (j:=2) (L:=3) (mods:=[8, 9, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_12x1 : Row.Valid 9 51 ⟨2,3,12⟩ :=
  Row.certifyTrial (d:=1) ready2_3_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
