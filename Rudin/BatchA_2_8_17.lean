/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_8_17 : Pattern := ⟨2,8,17,by decide,by decide,by decide⟩

theorem ready2_8_17 : c2_8_17.Ready 39 :=
  c2_8_17.fastReady_sound (d:=34) (g:=2) (j:=2) (L:=3) (mods:=[8, 9, 5, 17])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_8_17x1 : Row.Valid 9 51 ⟨2,8,17⟩ :=
  Row.certifyTrial (d:=1) ready2_8_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
