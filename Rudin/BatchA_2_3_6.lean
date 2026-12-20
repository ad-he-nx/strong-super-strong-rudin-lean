/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_6 : Pattern := ⟨2,3,6,by decide,by decide,by decide⟩

theorem ready2_3_6 : c2_3_6.Ready 49 :=
  c2_3_6.fastReady_sound (d:=2) (g:=3) (j:=2) (L:=3) (mods:=[9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_6x1 : Row.Valid 9 51 ⟨2,3,6⟩ :=
  Row.certifyTrial (d:=1) ready2_3_6 (by decide +kernel) (by decide) (by decide)

theorem row2_3_6x2 : Row.Valid 9 51 ⟨4,6,12⟩ :=
  Row.certifyTrial (d:=2) ready2_3_6 (by decide +kernel) (by decide) (by decide)

theorem row2_3_6x3 : Row.Valid 9 51 ⟨6,9,18⟩ :=
  Row.certifyTrial (d:=3) ready2_3_6 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
