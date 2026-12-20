/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_8_20 : Pattern := ⟨5,8,20,by decide,by decide,by decide⟩

theorem ready5_8_20 : c5_8_20.Ready 38 :=
  c5_8_20.fastReady_sound (d:=10) (g:=4) (j:=2) (L:=3) (mods:=[9, 8, 16, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_8_20x1 : Row.Valid 9 51 ⟨5,8,20⟩ :=
  Row.certifyTrial (d:=1) ready5_8_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
