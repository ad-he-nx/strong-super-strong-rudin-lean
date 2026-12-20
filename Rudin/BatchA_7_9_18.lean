/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_9_18 : Pattern := ⟨7,9,18,by decide,by decide,by decide⟩

theorem ready7_9_18 : c7_9_18.Ready 50 :=
  c7_9_18.fastReady_sound (d:=2) (g:=9) (j:=2) (L:=3) (mods:=[8, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row7_9_18x1 : Row.Valid 9 51 ⟨7,9,18⟩ :=
  Row.certifyTrial (d:=1) ready7_9_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
