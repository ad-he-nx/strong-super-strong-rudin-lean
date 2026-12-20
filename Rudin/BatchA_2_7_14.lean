/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_7_14 : Pattern := ⟨2,7,14,by decide,by decide,by decide⟩

theorem ready2_7_14 : c2_7_14.Ready 41 :=
  c2_7_14.fastReady_sound (d:=2) (g:=7) (j:=2) (L:=3) (mods:=[5, 8, 3, 9, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_7_14x1 : Row.Valid 9 51 ⟨2,7,14⟩ :=
  Row.certifyTrial (d:=1) ready2_7_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
