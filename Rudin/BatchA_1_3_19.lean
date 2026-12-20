/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_19 : Pattern := ⟨1,3,19,by decide,by decide,by decide⟩

theorem ready1_3_19 : c1_3_19.Ready 44 :=
  c1_3_19.fastReady_sound (d:=57) (g:=1) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_19x1 : Row.Valid 9 51 ⟨1,3,19⟩ :=
  Row.certifyTrial (d:=1) ready1_3_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
