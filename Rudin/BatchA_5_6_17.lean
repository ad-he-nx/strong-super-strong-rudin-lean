/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_17 : Pattern := ⟨5,6,17,by decide,by decide,by decide⟩

theorem ready5_6_17 : c5_6_17.Ready 54 :=
  c5_6_17.fastReady_sound (d:=102) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 17, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_6_17x1 : Row.Valid 9 51 ⟨5,6,17⟩ :=
  Row.certifyTrial (d:=1) ready5_6_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
