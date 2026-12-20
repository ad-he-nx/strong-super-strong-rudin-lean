/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_8_18 : Pattern := ⟨5,8,18,by decide,by decide,by decide⟩

theorem ready5_8_18 : c5_8_18.Ready 59 :=
  c5_8_18.fastReady_sound (d:=1) (g:=12) (j:=2) (L:=3) (mods:=[3, 5, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_8_18x1 : Row.Valid 9 51 ⟨5,8,18⟩ :=
  Row.certifyTrial (d:=1) ready5_8_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
