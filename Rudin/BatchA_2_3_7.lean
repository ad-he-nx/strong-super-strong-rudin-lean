/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_7 : Pattern := ⟨2,3,7,by decide,by decide,by decide⟩

theorem ready2_3_7 : c2_3_7.Ready 60 :=
  c2_3_7.fastReady_sound (d:=21) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 7, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_7x1 : Row.Valid 9 51 ⟨2,3,7⟩ :=
  Row.certifyTrial (d:=1) ready2_3_7 (by decide +kernel) (by decide) (by decide)

theorem row2_3_7x2 : Row.Valid 9 51 ⟨4,6,14⟩ :=
  Row.certifyTrial (d:=2) ready2_3_7 (by decide +kernel) (by decide) (by decide)

theorem row2_3_7x3 : Row.Valid 9 51 ⟨6,9,21⟩ :=
  Row.certifyTrial (d:=3) ready2_3_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
