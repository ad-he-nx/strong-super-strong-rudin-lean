/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_7_11 : Pattern := ⟨1,7,11,by decide,by decide,by decide⟩

theorem ready1_7_11 : c1_7_11.Ready 44 :=
  c1_7_11.fastReady_sound (d:=77) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 7, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_7_11x1 : Row.Valid 9 51 ⟨1,7,11⟩ :=
  Row.certifyTrial (d:=1) ready1_7_11 (by decide +kernel) (by decide) (by decide)

theorem row1_7_11x2 : Row.Valid 9 51 ⟨2,14,22⟩ :=
  Row.certifyTrial (d:=2) ready1_7_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
