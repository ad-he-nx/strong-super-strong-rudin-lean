/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_22 : Pattern := ⟨3,4,22,by decide,by decide,by decide⟩

theorem ready3_4_22 : c3_4_22.Ready 42 :=
  c3_4_22.fastReady_sound (d:=22) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_4_22x1 : Row.Valid 9 51 ⟨3,4,22⟩ :=
  Row.certifyTrial (d:=1) ready3_4_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
