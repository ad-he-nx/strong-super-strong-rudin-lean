/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_6 : Pattern := ⟨1,2,6,by decide,by decide,by decide⟩

theorem ready1_2_6 : c1_2_6.Ready 49 :=
  c1_2_6.fastReady_sound (d:=3) (g:=2) (j:=2) (L:=3) (mods:=[5, 3, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_6x1 : Row.Valid 9 51 ⟨1,2,6⟩ :=
  Row.certifyTrial (d:=1) ready1_2_6 (by decide +kernel) (by decide) (by decide)

theorem row1_2_6x2 : Row.Valid 9 51 ⟨2,4,12⟩ :=
  Row.certifyTrial (d:=2) ready1_2_6 (by decide +kernel) (by decide) (by decide)

theorem row1_2_6x3 : Row.Valid 9 51 ⟨3,6,18⟩ :=
  Row.certifyTrial (d:=3) ready1_2_6 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
