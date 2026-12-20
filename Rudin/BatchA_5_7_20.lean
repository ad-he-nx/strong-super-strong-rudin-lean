/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_7_20 : Pattern := ⟨5,7,20,by decide,by decide,by decide⟩

theorem ready5_7_20 : c5_7_20.Ready 44 :=
  c5_7_20.fastReady_sound (d:=35) (g:=2) (j:=2) (L:=3) (mods:=[7, 3, 8, 9, 13, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_7_20x1 : Row.Valid 9 51 ⟨5,7,20⟩ :=
  Row.certifyTrial (d:=1) ready5_7_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
