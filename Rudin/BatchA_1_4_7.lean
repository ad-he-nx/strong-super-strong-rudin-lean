/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_7 : Pattern := ⟨1,4,7,by decide,by decide,by decide⟩

theorem ready1_4_7 : c1_4_7.Ready 64 :=
  c1_4_7.fastReady_sound (d:=7) (g:=2) (j:=2) (L:=3) (mods:=[9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_4_7x1 : Row.Valid 9 51 ⟨1,4,7⟩ :=
  Row.certifyTrial (d:=1) ready1_4_7 (by decide +kernel) (by decide) (by decide)

theorem row1_4_7x2 : Row.Valid 9 51 ⟨2,8,14⟩ :=
  Row.certifyTrial (d:=2) ready1_4_7 (by decide +kernel) (by decide) (by decide)

theorem row1_4_7x3 : Row.Valid 9 51 ⟨3,12,21⟩ :=
  Row.certifyTrial (d:=3) ready1_4_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
