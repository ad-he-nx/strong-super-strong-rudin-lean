/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_6 : Pattern := ⟨1,4,6,by decide,by decide,by decide⟩

theorem ready1_4_6 : c1_4_6.Ready 65 :=
  c1_4_6.fastReady_sound (d:=6) (g:=2) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_4_6x1 : Row.Valid 9 51 ⟨1,4,6⟩ :=
  Row.certifyTrial (d:=1) ready1_4_6 (by decide +kernel) (by decide) (by decide)

theorem row1_4_6x2 : Row.Valid 9 51 ⟨2,8,12⟩ :=
  Row.certifyTrial (d:=2) ready1_4_6 (by decide +kernel) (by decide) (by decide)

theorem row1_4_6x3 : Row.Valid 9 51 ⟨3,12,18⟩ :=
  Row.certifyTrial (d:=3) ready1_4_6 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
