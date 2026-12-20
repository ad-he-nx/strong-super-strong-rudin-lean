/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_16 : Pattern := ⟨1,3,16,by decide,by decide,by decide⟩

theorem ready1_3_16 : c1_3_16.Ready 55 :=
  c1_3_16.fastReady_sound (d:=3) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 5, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_16x1 : Row.Valid 9 51 ⟨1,3,16⟩ :=
  Row.certifyTrial (d:=1) ready1_3_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
