/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_9_17 : Pattern := ⟨3,9,17,by decide,by decide,by decide⟩

theorem ready3_9_17 : c3_9_17.Ready 39 :=
  c3_9_17.fastReady_sound (d:=17) (g:=3) (j:=2) (L:=3) (mods:=[8, 9, 16, 17])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_9_17x1 : Row.Valid 9 51 ⟨3,9,17⟩ :=
  Row.certifyTrial (d:=1) ready3_9_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
