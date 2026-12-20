/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_9_17 : Pattern := ⟨5,9,17,by decide,by decide,by decide⟩

theorem ready5_9_17 : c5_9_17.Ready 46 :=
  c5_9_17.fastReady_sound (d:=17) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 17])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_9_17x1 : Row.Valid 9 51 ⟨5,9,17⟩ :=
  Row.certifyTrial (d:=1) ready5_9_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
