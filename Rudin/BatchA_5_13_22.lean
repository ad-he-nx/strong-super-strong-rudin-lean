/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_13_22 : Pattern := ⟨5,13,22,by decide,by decide,by decide⟩

theorem ready5_13_22 : c5_13_22.Ready 44 :=
  c5_13_22.fastReady_sound (d:=286) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 8, 16, 17, 11, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_13_22x1 : Row.Valid 9 51 ⟨5,13,22⟩ :=
  Row.certifyTrial (d:=1) ready5_13_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
