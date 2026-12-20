/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_9_15 : Pattern := ⟨4,9,15,by decide,by decide,by decide⟩

theorem ready4_9_15 : c4_9_15.Ready 67 :=
  c4_9_15.fastReady_sound (d:=15) (g:=3) (j:=2) (L:=3) (mods:=[5, 9, 8, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_9_15x1 : Row.Valid 9 51 ⟨4,9,15⟩ :=
  Row.certifyTrial (d:=1) ready4_9_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
