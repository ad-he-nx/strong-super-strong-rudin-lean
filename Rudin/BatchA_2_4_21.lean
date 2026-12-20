/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_4_21 : Pattern := ⟨2,4,21,by decide,by decide,by decide⟩

theorem ready2_4_21 : c2_4_21.Ready 37 :=
  c2_4_21.fastReady_sound (d:=21) (g:=2) (j:=2) (L:=3) (mods:=[8, 7, 3, 16, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_4_21x1 : Row.Valid 9 51 ⟨2,4,21⟩ :=
  Row.certifyTrial (d:=1) ready2_4_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
