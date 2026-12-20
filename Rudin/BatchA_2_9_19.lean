/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_9_19 : Pattern := ⟨2,9,19,by decide,by decide,by decide⟩

theorem ready2_9_19 : c2_9_19.Ready 51 :=
  c2_9_19.fastReady_sound (d:=19) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 16, 19])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_9_19x1 : Row.Valid 9 51 ⟨2,9,19⟩ :=
  Row.certifyTrial (d:=1) ready2_9_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
