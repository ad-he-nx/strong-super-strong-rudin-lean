/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_15 : Pattern := ⟨4,5,15,by decide,by decide,by decide⟩

theorem ready4_5_15 : c4_5_15.Ready 46 :=
  c4_5_15.fastReady_sound (d:=3) (g:=5) (j:=2) (L:=3) (mods:=[3, 8, 9, 11, 16, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_5_15x1 : Row.Valid 9 51 ⟨4,5,15⟩ :=
  Row.certifyTrial (d:=1) ready4_5_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
