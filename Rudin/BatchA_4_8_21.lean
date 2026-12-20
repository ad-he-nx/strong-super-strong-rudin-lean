/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_8_21 : Pattern := ⟨4,8,21,by decide,by decide,by decide⟩

theorem ready4_8_21 : c4_8_21.Ready 37 :=
  c4_8_21.fastReady_sound (d:=42) (g:=2) (j:=2) (L:=3) (mods:=[7, 3, 8, 9, 17])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_8_21x1 : Row.Valid 9 51 ⟨4,8,21⟩ :=
  Row.certifyTrial (d:=1) ready4_8_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
