/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_10_15 : Pattern := ⟨4,10,15,by decide,by decide,by decide⟩

theorem ready4_10_15 : c4_10_15.Ready 47 :=
  c4_10_15.fastReady_sound (d:=6) (g:=5) (j:=2) (L:=3) (mods:=[3, 8, 11, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_10_15x1 : Row.Valid 9 51 ⟨4,10,15⟩ :=
  Row.certifyTrial (d:=1) ready4_10_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
