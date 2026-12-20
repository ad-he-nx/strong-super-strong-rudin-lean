/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_4 : Pattern := ⟨1,2,4,by decide,by decide,by decide⟩

theorem ready1_2_4 : c1_2_4.Ready 56 :=
  c1_2_4.fastReady_sound (d:=2) (g:=2) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_4x1 : Row.Valid 9 51 ⟨1,2,4⟩ :=
  Row.certifyTrial (d:=1) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x2 : Row.Valid 9 51 ⟨2,4,8⟩ :=
  Row.certifyTrial (d:=2) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x3 : Row.Valid 9 51 ⟨3,6,12⟩ :=
  Row.certifyTrial (d:=3) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x4 : Row.Valid 9 51 ⟨4,8,16⟩ :=
  Row.certifyTrial (d:=4) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x5 : Row.Valid 9 51 ⟨5,10,20⟩ :=
  Row.certifyTrial (d:=5) ready1_2_4 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
