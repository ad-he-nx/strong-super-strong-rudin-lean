/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_5_17 : Pattern := ⟨1,5,17,by decide,by decide,by decide⟩

theorem ready1_5_17 : c1_5_17.Ready 39 :=
  c1_5_17.fastReady_sound (d:=85) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 9, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_5_17x1 : Row.Valid 9 51 ⟨1,5,17⟩ :=
  Row.certifyTrial (d:=1) ready1_5_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
