/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_9_18 : Pattern := ⟨4,9,18,by decide,by decide,by decide⟩

theorem ready4_9_18 : c4_9_18.Ready 39 :=
  c4_9_18.fastReady_sound (d:=2) (g:=9) (j:=2) (L:=3) (mods:=[5, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_9_18x1 : Row.Valid 9 51 ⟨4,9,18⟩ :=
  Row.certifyTrial (d:=1) ready4_9_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
