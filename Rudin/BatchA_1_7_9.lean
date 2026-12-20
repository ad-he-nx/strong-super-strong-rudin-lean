/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_7_9 : Pattern := ⟨1,7,9,by decide,by decide,by decide⟩

theorem ready1_7_9 : c1_7_9.Ready 64 :=
  c1_7_9.fastReady_sound (d:=7) (g:=3) (j:=2) (L:=3) (mods:=[3, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_7_9x1 : Row.Valid 9 51 ⟨1,7,9⟩ :=
  Row.certifyTrial (d:=1) ready1_7_9 (by decide +kernel) (by decide) (by decide)

theorem row1_7_9x2 : Row.Valid 9 51 ⟨2,14,18⟩ :=
  Row.certifyTrial (d:=2) ready1_7_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
