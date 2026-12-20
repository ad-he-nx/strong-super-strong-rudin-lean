/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_18 : Pattern := ⟨1,3,18,by decide,by decide,by decide⟩

theorem ready1_3_18 : c1_3_18.Ready 50 :=
  c1_3_18.fastReady_sound (d:=6) (g:=3) (j:=2) (L:=3) (mods:=[5, 8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_18x1 : Row.Valid 9 51 ⟨1,3,18⟩ :=
  Row.certifyTrial (d:=1) ready1_3_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
