/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_11_14 : Pattern := ⟨2,11,14,by decide,by decide,by decide⟩

theorem ready2_11_14 : c2_11_14.Ready 43 :=
  c2_11_14.fastReady_sound (d:=154) (g:=1) (j:=2) (L:=3) (mods:=[8, 9, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_11_14x1 : Row.Valid 9 51 ⟨2,11,14⟩ :=
  Row.certifyTrial (d:=1) ready2_11_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
