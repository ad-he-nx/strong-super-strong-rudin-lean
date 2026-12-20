/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_20 : Pattern := ⟨1,4,20,by decide,by decide,by decide⟩

theorem ready1_4_20 : c1_4_20.Ready 38 :=
  c1_4_20.fastReady_sound (d:=5) (g:=4) (j:=2) (L:=3) (mods:=[5, 3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_4_20x1 : Row.Valid 9 51 ⟨1,4,20⟩ :=
  Row.certifyTrial (d:=1) ready1_4_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
