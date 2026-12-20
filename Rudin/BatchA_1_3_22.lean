/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_22 : Pattern := ⟨1,3,22,by decide,by decide,by decide⟩

theorem ready1_3_22 : c1_3_22.Ready 56 :=
  c1_3_22.fastReady_sound (d:=66) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_22x1 : Row.Valid 9 51 ⟨1,3,22⟩ :=
  Row.certifyTrial (d:=1) ready1_3_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
