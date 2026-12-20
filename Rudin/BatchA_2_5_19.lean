/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_5_19 : Pattern := ⟨2,5,19,by decide,by decide,by decide⟩

theorem ready2_5_19 : c2_5_19.Ready 49 :=
  c2_5_19.fastReady_sound (d:=95) (g:=1) (j:=2) (L:=3) (mods:=[8, 7, 3, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_5_19x1 : Row.Valid 9 51 ⟨2,5,19⟩ :=
  Row.certifyTrial (d:=1) ready2_5_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
