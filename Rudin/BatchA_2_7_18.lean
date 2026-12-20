/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_7_18 : Pattern := ⟨2,7,18,by decide,by decide,by decide⟩

theorem ready2_7_18 : c2_7_18.Ready 39 :=
  c2_7_18.fastReady_sound (d:=14) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 7, 11, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_7_18x1 : Row.Valid 9 51 ⟨2,7,18⟩ :=
  Row.certifyTrial (d:=1) ready2_7_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
