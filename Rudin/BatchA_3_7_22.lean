/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_7_22 : Pattern := ⟨3,7,22,by decide,by decide,by decide⟩

theorem ready3_7_22 : c3_7_22.Ready 51 :=
  c3_7_22.fastReady_sound (d:=154) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 7, 19, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_7_22x1 : Row.Valid 9 51 ⟨3,7,22⟩ :=
  Row.certifyTrial (d:=1) ready3_7_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
