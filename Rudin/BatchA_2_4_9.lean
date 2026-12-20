/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_4_9 : Pattern := ⟨2,4,9,by decide,by decide,by decide⟩

theorem ready2_4_9 : c2_4_9.Ready 44 :=
  c2_4_9.fastReady_sound (d:=1) (g:=6) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_4_9x1 : Row.Valid 9 51 ⟨2,4,9⟩ :=
  Row.certifyTrial (d:=1) ready2_4_9 (by decide +kernel) (by decide) (by decide)

theorem row2_4_9x2 : Row.Valid 9 51 ⟨4,8,18⟩ :=
  Row.certifyTrial (d:=2) ready2_4_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
