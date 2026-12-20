/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_8_12 : Pattern := ⟨1,8,12,by decide,by decide,by decide⟩

theorem ready1_8_12 : c1_8_12.Ready 44 :=
  c1_8_12.fastReady_sound (d:=6) (g:=4) (j:=2) (L:=3) (mods:=[7, 3, 8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_8_12x1 : Row.Valid 9 51 ⟨1,8,12⟩ :=
  Row.certifyTrial (d:=1) ready1_8_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
