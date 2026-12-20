/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_7_20 : Pattern := ⟨2,7,20,by decide,by decide,by decide⟩

theorem ready2_7_20 : c2_7_20.Ready 46 :=
  c2_7_20.fastReady_sound (d:=35) (g:=2) (j:=2) (L:=3) (mods:=[5, 3, 8, 7, 13, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_7_20x1 : Row.Valid 9 51 ⟨2,7,20⟩ :=
  Row.certifyTrial (d:=1) ready2_7_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
