/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_14 : Pattern := ⟨4,5,14,by decide,by decide,by decide⟩

theorem ready4_5_14 : c4_5_14.Ready 49 :=
  c4_5_14.fastReady_sound (d:=70) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_5_14x1 : Row.Valid 9 51 ⟨4,5,14⟩ :=
  Row.certifyTrial (d:=1) ready4_5_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
