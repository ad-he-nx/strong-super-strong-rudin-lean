/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_7_12 : Pattern := ⟨3,7,12,by decide,by decide,by decide⟩

theorem ready3_7_12 : c3_7_12.Ready 71 :=
  c3_7_12.fastReady_sound (d:=21) (g:=2) (j:=2) (L:=3) (mods:=[8, 7, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_7_12x1 : Row.Valid 9 51 ⟨3,7,12⟩ :=
  Row.certifyTrial (d:=1) ready3_7_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
