/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_12 : Pattern := ⟨4,5,12,by decide,by decide,by decide⟩

theorem ready4_5_12 : c4_5_12.Ready 41 :=
  c4_5_12.fastReady_sound (d:=15) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 5, 9, 7, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_5_12x1 : Row.Valid 9 51 ⟨4,5,12⟩ :=
  Row.certifyTrial (d:=1) ready4_5_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
