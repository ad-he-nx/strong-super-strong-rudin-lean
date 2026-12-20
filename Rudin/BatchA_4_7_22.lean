/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_22 : Pattern := ⟨4,7,22,by decide,by decide,by decide⟩

theorem ready4_7_22 : c4_7_22.Ready 37 :=
  c4_7_22.fastReady_sound (d:=154) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 9, 16, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_7_22x1 : Row.Valid 9 51 ⟨4,7,22⟩ :=
  Row.certifyTrial (d:=1) ready4_7_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
