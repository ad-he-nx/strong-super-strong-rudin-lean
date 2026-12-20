/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_5_20 : Pattern := ⟨1,5,20,by decide,by decide,by decide⟩

theorem ready1_5_20 : c1_5_20.Ready 55 :=
  c1_5_20.fastReady_sound (d:=1) (g:=10) (j:=2) (L:=3) (mods:=[8, 3, 9, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_5_20x1 : Row.Valid 9 51 ⟨1,5,20⟩ :=
  Row.certifyTrial (d:=1) ready1_5_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
