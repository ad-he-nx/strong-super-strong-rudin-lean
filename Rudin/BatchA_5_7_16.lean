/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_7_16 : Pattern := ⟨5,7,16,by decide,by decide,by decide⟩

theorem ready5_7_16 : c5_7_16.Ready 46 :=
  c5_7_16.fastReady_sound (d:=7) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 5, 11, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_7_16x1 : Row.Valid 9 51 ⟨5,7,16⟩ :=
  Row.certifyTrial (d:=1) ready5_7_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
