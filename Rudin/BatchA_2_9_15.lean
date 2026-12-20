/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_9_15 : Pattern := ⟨2,9,15,by decide,by decide,by decide⟩

theorem ready2_9_15 : c2_9_15.Ready 55 :=
  c2_9_15.fastReady_sound (d:=15) (g:=3) (j:=2) (L:=3) (mods:=[9, 8, 7, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_9_15x1 : Row.Valid 9 51 ⟨2,9,15⟩ :=
  Row.certifyTrial (d:=1) ready2_9_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
