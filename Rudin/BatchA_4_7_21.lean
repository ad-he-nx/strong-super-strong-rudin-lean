/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_21 : Pattern := ⟨4,7,21,by decide,by decide,by decide⟩

theorem ready4_7_21 : c4_7_21.Ready 51 :=
  c4_7_21.fastReady_sound (d:=3) (g:=7) (j:=2) (L:=3) (mods:=[3, 8, 16, 17, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_7_21x1 : Row.Valid 9 51 ⟨4,7,21⟩ :=
  Row.certifyTrial (d:=1) ready4_7_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
