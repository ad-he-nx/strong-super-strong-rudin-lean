/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_9 : Pattern := ⟨2,3,9,by decide,by decide,by decide⟩

theorem ready2_3_9 : c2_3_9.Ready 63 :=
  c2_3_9.fastReady_sound (d:=3) (g:=3) (j:=2) (L:=3) (mods:=[8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_9x1 : Row.Valid 9 51 ⟨2,3,9⟩ :=
  Row.certifyTrial (d:=1) ready2_3_9 (by decide +kernel) (by decide) (by decide)

theorem row2_3_9x2 : Row.Valid 9 51 ⟨4,6,18⟩ :=
  Row.certifyTrial (d:=2) ready2_3_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
