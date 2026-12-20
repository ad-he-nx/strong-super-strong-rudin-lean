/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_5_8 : Pattern := ⟨2,5,8,by decide,by decide,by decide⟩

theorem ready2_5_8 : c2_5_8.Ready 47 :=
  c2_5_8.fastReady_sound (d:=10) (g:=2) (j:=2) (L:=3) (mods:=[5, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_5_8x1 : Row.Valid 9 51 ⟨2,5,8⟩ :=
  Row.certifyTrial (d:=1) ready2_5_8 (by decide +kernel) (by decide) (by decide)

theorem row2_5_8x2 : Row.Valid 9 51 ⟨4,10,16⟩ :=
  Row.certifyTrial (d:=2) ready2_5_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
