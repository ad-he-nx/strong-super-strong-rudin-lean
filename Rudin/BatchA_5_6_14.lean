/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_14 : Pattern := ⟨5,6,14,by decide,by decide,by decide⟩

theorem ready5_6_14 : c5_6_14.Ready 47 :=
  c5_6_14.fastReady_sound (d:=21) (g:=2) (j:=2) (L:=3) (mods:=[3, 5, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_6_14x1 : Row.Valid 9 51 ⟨5,6,14⟩ :=
  Row.certifyTrial (d:=1) ready5_6_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
