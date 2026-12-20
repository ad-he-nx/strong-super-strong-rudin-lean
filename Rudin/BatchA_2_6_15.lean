/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_6_15 : Pattern := ⟨2,6,15,by decide,by decide,by decide⟩

theorem ready2_6_15 : c2_6_15.Ready 40 :=
  c2_6_15.fastReady_sound (d:=10) (g:=3) (j:=2) (L:=3) (mods:=[8, 9, 5, 13, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_6_15x1 : Row.Valid 9 51 ⟨2,6,15⟩ :=
  Row.certifyTrial (d:=1) ready2_6_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
