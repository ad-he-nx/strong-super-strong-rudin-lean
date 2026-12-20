/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_7_21 : Pattern := ⟨1,7,21,by decide,by decide,by decide⟩

theorem ready1_7_21 : c1_7_21.Ready 43 :=
  c1_7_21.fastReady_sound (d:=3) (g:=7) (j:=2) (L:=3) (mods:=[3, 5, 8, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_7_21x1 : Row.Valid 9 51 ⟨1,7,21⟩ :=
  Row.certifyTrial (d:=1) ready1_7_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
