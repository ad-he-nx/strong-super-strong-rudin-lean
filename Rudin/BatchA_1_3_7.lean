/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_7 : Pattern := ⟨1,3,7,by decide,by decide,by decide⟩

theorem ready1_3_7 : c1_3_7.Ready 58 :=
  c1_3_7.fastReady_sound (d:=21) (g:=1) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_7x1 : Row.Valid 9 51 ⟨1,3,7⟩ :=
  Row.certifyTrial (d:=1) ready1_3_7 (by decide +kernel) (by decide) (by decide)

theorem row1_3_7x2 : Row.Valid 9 51 ⟨2,6,14⟩ :=
  Row.certifyTrial (d:=2) ready1_3_7 (by decide +kernel) (by decide) (by decide)

theorem row1_3_7x3 : Row.Valid 9 51 ⟨3,9,21⟩ :=
  Row.certifyTrial (d:=3) ready1_3_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
