/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_18 : Pattern := ⟨4,5,18,by decide,by decide,by decide⟩

theorem ready4_5_18 : c4_5_18.Ready 38 :=
  c4_5_18.fastReady_sound (d:=10) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 7, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_5_18x1 : Row.Valid 9 51 ⟨4,5,18⟩ :=
  Row.certifyTrial (d:=1) ready4_5_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
