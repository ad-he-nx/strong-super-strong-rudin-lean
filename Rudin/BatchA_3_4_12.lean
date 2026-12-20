/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_12 : Pattern := ⟨3,4,12,by decide,by decide,by decide⟩

theorem ready3_4_12 : c3_4_12.Ready 41 :=
  c3_4_12.fastReady_sound (d:=3) (g:=4) (j:=2) (L:=3) (mods:=[9, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_4_12x1 : Row.Valid 9 51 ⟨3,4,12⟩ :=
  Row.certifyTrial (d:=1) ready3_4_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
