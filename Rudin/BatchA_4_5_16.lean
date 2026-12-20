/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_16 : Pattern := ⟨4,5,16,by decide,by decide,by decide⟩

theorem ready4_5_16 : c4_5_16.Ready 39 :=
  c4_5_16.fastReady_sound (d:=5) (g:=4) (j:=2) (L:=3) (mods:=[5, 3, 8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_5_16x1 : Row.Valid 9 51 ⟨4,5,16⟩ :=
  Row.certifyTrial (d:=1) ready4_5_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
