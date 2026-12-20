/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_16 : Pattern := ⟨2,3,16,by decide,by decide,by decide⟩

theorem ready2_3_16 : c2_3_16.Ready 39 :=
  c2_3_16.fastReady_sound (d:=3) (g:=4) (j:=2) (L:=3) (mods:=[8, 3, 7, 9, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_16x1 : Row.Valid 9 51 ⟨2,3,16⟩ :=
  Row.certifyTrial (d:=1) ready2_3_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
